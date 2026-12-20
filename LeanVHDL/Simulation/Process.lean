/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.Simulation.History

/-!
# Compiling VHDL processes for simulation

Process compilation binds signal references and driver IDs in the elaborated
hierarchy. The resulting instructions retain loop bodies, procedure calls and
waits so execution can resume at the next statement after a suspension.

Signal parameters designate the caller's signals. Constant parameters and
loop bounds are evaluated when the corresponding code executes.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Static bindings visible while compiling one process or procedure. -/
private structure Context where
  /-- Shared routing and elaborated design containing the process. -/
  kernel : Kernel
  /-- Process responsible for all assignments, including procedure calls. -/
  pid : ProcessId
  /-- Instance in which to resolve references. -/
  owner : InstanceId
  /-- Signal parameters bound to the caller’s selected leaves. -/
  aliases : List (DeclId × Concurrent.Selected) := []
  /-- Sequential loop parameters, distinct from elaborated generate parameters. -/
  loopParameters : List DeclId := []
  /-- Active procedure declarations, used to reject recursive expansion. -/
  calls : List DeclId := []

/-- Resolve names once, rejecting dynamic selectors instead of freezing their
initial values into the process. -/
private def selection (ctx : Context) (expr : Expr) : Result Concurrent.Selected := do
  unless Concurrent.staticName 1024 expr do
    errorAt expr.origin .unsupported "simulation requires a static signal selection"
  if let .reference id := expr.term then
    if let some selected := ctx.aliases.lookup id then return selected
  Concurrent.selectSignal ctx.kernel.design ctx.owner expr

/-- A sensitivity list listens to each selected element independently. -/
private def sensitivity (ctx : Context) (signals : List Expr) : Result (List Nat) := do
  let selected ← signals.mapM (selection ctx)
  return (selected.flatMap (·.leaves)).map ctx.kernel.slot

/-- Find the driver's identity for each target leaf within this process. -/
private def driverIndices (ctx : Context) (selected : Concurrent.Selected) (origin : Origin) :
    Result (List Nat) :=
  selected.leaves.mapM fun leaf => do
    let route := ctx.kernel.routes[ctx.kernel.slot leaf]!
    let some index := route.drivers.find? (fun i => ctx.kernel.design.drivers[i]!.process == ctx.pid)
      | errorAt origin .invalidDriver "process has no driver for the selected signal"
    return index

/-- Read exactly the selected elements from the activation snapshot. -/
private def readSignal (ctx : Context) (expr : Expr) : Result ReadValue := do
  let selected ← selection ctx expr
  let slots := selected.leaves.map ctx.kernel.slot
  let vector := !selected.subtype.indices.isEmpty
  return fun snapshot _ =>
    selectionValue vector (slots.map fun i => snapshot.history[i]!.current) expr.origin

/-- Evaluate a predefined operator. BIT and BOOLEAN have short-circuit
semantics for AND, NAND, OR and NOR (VHDL-2008 §9.2.2). -/
private def operation (library : Library) (op : String) (domain result : TypeId)
    (args : List ReadValue) (origin : Origin) : ReadValue := fun values locals => do
  let operands ← match args with
    | [left, right] => do
      let x ← left values locals
      if domain == Builtin.bit || domain == Builtin.boolean then
        if (x == boolValue false && (op == "and" || op == "nand")) ||
            (x == boolValue true && (op == "or" || op == "nor")) then
          pure [x, x]
        else pure [x, ← right values locals]
      else pure [x, ← right values locals]
    | _ => args.mapM (· values locals)
  let some value := evalOperation library op domain result operands
    | errorAt origin .invalidLiteral s!"cannot evaluate operation '{op}'"
  return value

/-- Bind signal references to live object slots. Only immutable references may
use the elaboration evaluator's initial values. -/
private def expression (ctx : Context) :
    Nat → Expr → Result ReadValue
  | 0, e => errorAt e.origin .unsupported "simulation expression exceeds depth limit"
  | fuel + 1, e => do
    let design := ctx.kernel.design
    let owner := ctx.owner
    let library := design.program.behavior.library
    unless scalar library e.type || e.type == Builtin.logicVector || e.type == Builtin.bitVector do
      errorAt e.origin .unsupported "expected a scalar or vector expression"
    match e.term with
    | .literal value => return fun _ _ => .ok value
    | .reference id =>
      if let .object obj ← Behavior.binding library id then
        if obj.class_ == .signal || (ctx.aliases.lookup id).isSome then
          return ← readSignal ctx e
        if obj.class_ == .parameter || ctx.loopParameters.contains id then
          return fun _ locals => do
            let some value := locals.lookup id
              | errorAt e.origin .invalidCore "unbound procedure or loop parameter"
            return value
        unless [.constant, .generic_, .loopParameter].contains obj.class_ do
          errorAt e.origin .unsupported "mutable process objects require execution frames"
      let value ← Concurrent.evaluate design owner e
      return fun _ _ => .ok value
    | .index .. | .slice .. => readSignal ctx e
    | .attribute_ (.value base) name _ =>
      let selected ← selection ctx base
      let vector := !selected.subtype.indices.isEmpty
      if name == "driving_value" then
        let indices ← driverIndices ctx selected e.origin
        return fun snapshot _ => selectionValue vector (indices.map (snapshot.drivers[·]!)) e.origin
      historyAttribute (selected.leaves.map ctx.kernel.slot) vector name e.origin
    | .aggregate items =>
      if items.all (·.choices.isEmpty) then
        let reads ← items.mapM (fun item => expression ctx fuel item.value)
        return fun snapshot locals => do return .array (← reads.mapM (· snapshot locals))
      if items.any (·.value.staticness == .dynamic) then
        errorAt e.origin .unsupported "dynamic named aggregate in simulation"
      let value ← Concurrent.evaluate design owner e
      return fun _ _ => .ok value
    | .call callee arguments =>
      let op ← match callee with
        | .primitive op => pure op
        | .declaration id => do
          let .callable signature ← Behavior.binding library id
            | errorAt e.origin .invalidCore "missing subprogram binding"
          let some op := signature.primitive
            | errorAt e.origin .unsupported "user function calls during simulation are pending"
          pure op
      if ["rising_edge", "falling_edge"].contains op then
        let [arg] := arguments | errorAt e.origin .invalidCore "expected a clock argument"
        let [leaf] := (← selection ctx arg).leaves
          | errorAt e.origin .typeMismatch "expected a scalar clock signal"
        return edgeTest (ctx.kernel.slot leaf) arg.type (op == "rising_edge") e.origin
      let args ← arguments.mapM (expression ctx fuel)
      return operation library op (arguments.head?.map (·.type) |>.getD e.type) e.type args e.origin
    | .checkSubtype sid inner | .qualify sid inner =>
      let read ← expression ctx fuel inner
      let subtype ← Concurrent.specialize design owner sid
      return fun values locals => do
        let value ← read values locals
        unless Concurrent.valueInSubtype library 1024 subtype value do
          errorAt e.origin .typeMismatch "simulation value violates its subtype"
        return value
    | _ => errorAt e.origin .unsupported "unsupported simulation expression"

/-- A delay must be an exact, nonnegative number of femtoseconds. -/
private def delay (ctx : Context) (e : Expr) : Result (Snapshot → Locals → Result Nat) := do
  let read ← expression ctx 1024 e
  return fun values locals => do
    let .number n ← read values locals
      | errorAt e.origin .typeMismatch "expected a physical delay"
    let some duration := Duration.ofRat? n .fs
      | errorAt e.origin .invalidLiteral "expected a nonnegative whole number of femtoseconds"
    return duration.timeFs

/-- Replace the projected waveform from the first new transaction onward.
For inertial delay, preserve earlier transactions outside the rejection
window and the equal-valued suffix immediately preceding the new value. -/
private def project (old : List Transaction) (first : Transaction)
    (rejection : Nat) : List Transaction := Id.run do
  let earlier := old.takeWhile (·.timeFs < first.timeFs)
  if rejection == 0 then return earlier
  let cutoff := first.timeFs - rejection
  let mut keep := []
  let mut same := true
  for tx in earlier.reverse do
    same := same && tx.value == first.value
    if same || tx.timeFs < cutoff then keep := tx :: keep
  return keep

/-- Capture each waveform once, then project its transactions onto the driver
of each scalar element. Array positions follow the target’s declared direction. -/
private def assignment (ctx : Context) (target : Expr) (mode : Behavior.DelayMode)
    (elements : List Behavior.Transaction) (rhsOwner : InstanceId) : Result Instruction := do
  let design := ctx.kernel.design
  let selected ← selection ctx target
  let indices ← driverIndices ctx selected target.origin
  let inputs ← elements.mapM fun tx => do
    let some value := tx.value
      | errorAt target.origin .unsupported "disconnection transactions are pending"
    return (← expression {ctx with owner := rhsOwner} 1024 value, ← tx.after.mapM (delay ctx))
  let reject : Option (Snapshot → Locals → Result Nat) ← match mode with
    | .transport => pure (some (fun _ _ => .ok 0))
    | .inertial limit => limit.mapM (delay ctx)
  return .assign fun values locals pending => do
    let now := values.now.timeFs
    let mut updates : Array Transaction := #[]
    for (read, duration) in inputs do
      let value ← read values locals
      unless Concurrent.valueInSubtype design.program.behavior.library 1024
          selected.subtype value do
        errorAt target.origin .typeMismatch "assigned value violates the signal subtype"
      let timeFs := now + (← duration.mapM (· values locals)).getD 0
      if updates.back?.any (·.timeFs ≥ timeFs) then
        errorAt target.origin .invalidLiteral "waveform times must increase strictly"
      updates := updates.push {timeFs, value}
    let some first := updates[0]? | errorAt target.origin .invalidCore "empty waveform"
    let initial := first.timeFs - now
    let rejection := (← reject.mapM (· values locals)).getD initial
    if rejection > initial then
      errorAt target.origin .invalidLiteral "rejection limit exceeds the first delay"
    let mut queues := Array.replicate indices.length []
    for tx in updates do
      let items := match tx.value with
        | .array elements => elements
        | value => [value]
      for value in items, i in [:items.length] do
        queues := queues.modify i ({tx with value} :: ·)
    let mut result := pending
    for index in indices, queue in queues do
      let next := queue.reverse
      let first :: _ := next | errorAt target.origin .invalidCore "missing element transaction"
      let kept := project (result.getD index []) first rejection
      result := result.insert index (kept ++ next)
    return result

/-- Bind signal parameters by identity and ordinary inputs by value.
The caller's locals are restored when the procedure finishes. -/
private def procedure (ctx : Context) (id : DeclId) (args : List Expr) (origin : Origin) :
    Result (Context × List (DeclId × ReadValue) × List Behavior.Statement) := do
  if ctx.calls.contains id then
    errorAt origin .unsupported "recursive procedures require dynamic call frames"
  let program := ctx.kernel.design.program
  let body ← Concurrent.procedureBody program id
  let .subprogram owner := body.owner | errorAt origin .invalidCore "expected a procedure body"
  let .callable signature ← Behavior.binding program.behavior.library owner
    | errorAt origin .invalidCore "missing procedure signature"
  unless signature.parameters.length == args.length do
    errorAt origin .unsupported "procedure requires explicit actuals"
  let mut nested := {ctx with calls := id :: ctx.calls}
  let mut inputs := []
  for formal in signature.parameters, actual in args do
    let some key := formal.declaration | errorAt origin .invalidCore "unnamed procedure formal"
    if formal.class_ == .signal then
      nested := {nested with aliases := (key, ← selection ctx actual) :: nested.aliases}
    else if formal.class_ == .constant && formal.mode == .in_ then
      inputs := (key, ← expression ctx 1024 actual) :: inputs
    else
      errorAt origin .unsupported "expected a signal or constant input parameter"
  return (nested, inputs.reverse, body.statements)

/-- Compile statement sequences without unrolling loops or evaluating actuals early. -/
private def statements (ctx : Context) :
    Nat → List Behavior.Statement → Result (List Instruction)
  | 0, body => errorAt (body.head?.map (·.origin) |>.getD {}) .unsupported
      "simulation statements exceed depth limit"
  | fuel + 1, body => do
    let mut code : Array Instruction := #[]
    for stmt in body do
      match stmt.node with
      | .null_ | .assignSignal _ _ .unaffected => continue
      | .assignSignal target mode (.transactions elements) =>
        code := code.push (← assignment ctx target mode elements ctx.owner)
      | .branch condition yes no =>
        code := code.push (.branch (← expression ctx 1024 condition)
          (← statements ctx fuel yes) (← statements ctx fuel no))
      | .wait signals condition timeout =>
        let library := ctx.kernel.design.program.behavior.library
        let watched := if signals.isEmpty then
            condition.toList.flatMap (Concurrent.expressionSignals library 1024)
          else signals
        let ids ← sensitivity ctx watched
        let test ← condition.mapM (expression ctx 1024)
        code := code.push (.suspend ids.eraseDups test (← timeout.mapM (delay ctx)))
      | .loop_ _ scheme nested =>
        let inner := match scheme with
          | .for_ id _ => {ctx with loopParameters := id :: ctx.loopParameters}
          | _ => ctx
        let block ← statements inner fuel nested
        match scheme with
        | .forever => code := code.push (.repeatLoop none block)
        | .while_ condition =>
          code := code.push (.repeatLoop (some (← expression ctx 1024 condition)) block)
        | .for_ id range =>
          let left ← expression ctx 1024 range.left
          let right ← expression ctx 1024 range.right
          let bounds := fun values locals => do
            let a ← left values locals
            let b ← right values locals
            return Concurrent.Bounds.mk a b range.direction
          code := code.push (.forLoop id bounds block)
      | .call id args =>
        let (nested, inputs, stmts) ← procedure ctx id args stmt.origin
        code := code.push (.call inputs (← statements nested fuel stmts))
      | _ => errorAt stmt.origin .unsupported "unsupported sequential statement during simulation"
    return code.toList

/-- Infer the sensitivity of an explicit `process(all)`, including signal reads
inside loops and called procedure bodies. Signal formals resolve in the callee. -/
private def readSet (ctx : Context) : Nat → List Behavior.Statement → Result (List Nat)
  | 0, _ => errorAt {} .unsupported "sensitivity analysis exceeds depth limit"
  | fuel + 1, body => do
    let library := ctx.kernel.design.program.behavior.library
    let reads (expressions : List Expr) :=
      sensitivity ctx (expressions.flatMap (Concurrent.expressionSignals library 1024))
    let mut ids := []
    for stmt in body do
      match stmt.node with
      | .branch test yes no =>
        ids := (← reads [test]) ++ (← readSet ctx fuel (yes ++ no)) ++ ids
      | .loop_ _ scheme nested =>
        let bounds := match scheme with
          | .for_ _ range => [range.left, range.right]
          | .while_ condition => [condition]
          | .forever => []
        ids := (← reads bounds) ++ (← readSet ctx fuel nested) ++ ids
      | .call id args =>
        let (nested, _, stmts) ← procedure ctx id args stmt.origin
        ids := (← readSet nested fuel stmts) ++ ids
      | .assignSignal _ mode (.transactions elements) =>
        let rejection := match mode with
          | .inertial limit => limit.toList
          | .transport => []
        ids := (← reads (rejection ++ elements.filterMap (·.after))) ++ ids
      | _ => pure ()
      if let .explicit signals := Concurrent.equivalentSensitivity library stmt none then
        ids := (← sensitivity ctx signals) ++ ids
    return ids.eraseDups

/-- A sensitized process ends with an implicit wait. An unsensitized process
instead suspends at the waits in its own body or in called procedures. -/
def prepareProcess (kernel : Kernel) (pid : ProcessId) : Result ProcessState := do
  let design := kernel.design
  let some process := design.processes[pid.index]? | errorAt {} .invalidCore "unknown process"
  let program := design.program.behavior
  let ctx : Context := {kernel, pid, owner := process.owner}
  let compileBody (origin : Origin) (body : List Behavior.Statement) : Result ProcessState := do
    if process.postponed then errorAt origin .unsupported "postponed processes are pending"
    let code ← statements ctx 1024 body
    let ids ← match process.sensitivity with
      | .explicit signals => sensitivity ctx signals
      | .all => readSet ctx 1024 body
      | .absent => return {origin, body := code}
    return {origin, body := code ++ [.suspend ids.eraseDups none none]}
  match process.code with
  | .body scope =>
    let some body := program.bodies.find? (·.scope == scope)
      | errorAt {} .invalidCore "missing process body"
    compileBody body.origin body.statements
  | .equivalent stmt guard =>
    if guard.isSome then errorAt stmt.origin .unsupported "guarded assignments are pending"
    compileBody stmt.origin [stmt]
  | .association _ target actual =>
    let .explicit signals := process.sensitivity
      | errorAt target.origin .invalidCore "missing association sensitivity"
    let inputs ← sensitivity {ctx with owner := actual.owner} signals
    let assign ← assignment ctx target .transport [{value := actual.expression}] actual.owner
    return {origin := target.origin, body := [assign, .suspend inputs.eraseDups none none]}

end LeanVHDL.Simulation
