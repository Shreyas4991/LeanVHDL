/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.Simulation.History
import LeanVHDL.Simulation.Projection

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
  /-- Read-only signal parameters can also denote implicit signals. -/
  inputs : List (DeclId × Observation) := []
  /-- Writable signal parameters retain the caller's selected driver leaves. -/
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

/-- Compile all processes against one registry so identical attributes have
a single history and a single wake-up deadline. -/
private abbrev Compile := StateT (Array ImplicitSignal) Result

/-- Evaluate a static interval in the owning instance, including generic bounds. -/
private def interval (ctx : Context) (args : List Expr) : Result Nat := do
  let some arg := args.head? | return 0
  let .number n ← Concurrent.evaluate ctx.kernel.design ctx.owner arg
    | errorAt arg.origin .typeMismatch "expected a static time interval"
  let some duration := Duration.ofRat? n .fs
    | errorAt arg.origin .invalidLiteral "expected nonnegative whole femtoseconds"
  return duration.timeFs

/-- Allocate the source first, so nested attributes observe all of their
dependencies in the same update phase. The source slots include instance identity. -/
private def observe (ctx : Context) : Nat → Expr → Compile Observation
  | 0, e => liftM (errorAt e.origin .unsupported "signal attribute nesting limit exceeded")
  | fuel + 1, e => do
    if let .reference id := e.term then
      if let some source := ctx.inputs.lookup id then return source
    if let .attribute_ (.value base) name args := e.term then
      let source ← observe ctx fuel base
      let timeFs ← interval ctx args
      let kind ← match name with
        | "stable" => pure (ImplicitKind.stable timeFs)
        | "quiet" => pure (.quiet timeFs)
        | "transaction" => pure .transaction
        | "delayed" => pure (.delayed timeFs)
        | _ => liftM (errorAt e.origin .typeMismatch "expected a signal-valued attribute")
      let signals ← get
      let index ← match signals.findIdx? (fun s => s.source == source && s.kind == kind) with
        | some i => pure i
        | none => do
          set (signals.push {source, kind, origin := e.origin})
          pure signals.size
      return {slots := [ctx.kernel.routes.size + index], assemble := false}
    let selected ← selection ctx e
    return {
      slots := selected.leaves.map ctx.kernel.slot
      assemble := !selected.subtype.indices.isEmpty }

/-- A sensitivity list observes selected leaves or the attribute signal itself. -/
private def sensitivity (ctx : Context) (signals : List Expr) : Compile (List Nat) := do
  let selected ← signals.mapM (observe ctx 1024)
  return selected.flatMap (·.slots)

/-- Find the driver's identity for each target leaf within this process. -/
private def driverIndices (ctx : Context) (selected : Concurrent.Selected) (origin : Origin) :
    Result (List Nat) :=
  selected.leaves.mapM fun leaf => do
    let route := ctx.kernel.routes[ctx.kernel.slot leaf]!
    let some index := route.drivers.find? (fun i => ctx.kernel.design.drivers[i]!.process == ctx.pid)
      | errorAt origin .invalidDriver "process has no driver for the selected signal"
    return index

/-- Read exactly the selected elements from the activation snapshot. -/
private def readSignal (ctx : Context) (expr : Expr) : Compile ReadValue := do
  let source ← observe ctx 1024 expr
  return fun snapshot _ => do
    let values := source.slots.map fun i => snapshot.history[i]!.current
    selectionValue source.assemble values expr.origin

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
    Nat → Expr → Compile ReadValue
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
        if obj.parameterClass.getD obj.class_ == .signal then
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
      if isImplicitSignal e then return ← readSignal ctx e
      if name == "driving_value" then
        let selected ← selection ctx base
        let vector := !selected.subtype.indices.isEmpty
        let indices ← driverIndices ctx selected e.origin
        return fun snapshot _ => selectionValue vector (indices.map (snapshot.drivers[·]!)) e.origin
      let source ← observe ctx fuel base
      return ← historyAttribute source.slots source.assemble name e.origin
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
        let [slot] := (← observe ctx fuel arg).slots
          | errorAt e.origin .typeMismatch "expected a scalar clock signal"
        return edgeTest slot arg.type (op == "rising_edge") e.origin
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
private def delay (ctx : Context) (e : Expr) : Compile (Snapshot → Locals → Result Nat) := do
  let read ← expression ctx 1024 e
  return fun values locals => do
    let .number n ← read values locals
      | errorAt e.origin .typeMismatch "expected a physical delay"
    let some duration := Duration.ofRat? n .fs
      | errorAt e.origin .invalidLiteral "expected a nonnegative whole number of femtoseconds"
    return duration.timeFs

/-- Capture each waveform once, then project its transactions onto the driver
of each scalar element. Array positions follow the target’s declared direction. -/
private def assignment (ctx : Context) (target : Expr) (mode : Behavior.DelayMode)
    (elements : List Behavior.Transaction) (rhsOwner : InstanceId) : Compile Instruction := do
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
      let first :: later := queue.reverse
        | errorAt target.origin .invalidCore "missing element transaction"
      let waveform := Transaction.project (result.getD index []) first later rejection
      result := result.insert index waveform
    return result

/-- Bind signal parameters by identity and ordinary inputs by value.
The caller's locals are restored when the procedure finishes. -/
private def procedure (ctx : Context) (id : DeclId) (args : List Expr) (origin : Origin) :
    Compile (Context × List (DeclId × ReadValue) × List Behavior.Statement) := do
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
    if formal.class_ == .signal && formal.mode == .in_ then
      nested := {nested with inputs := (key, ← observe ctx 1024 actual) :: nested.inputs}
    else if formal.class_ == .signal then
      nested := {nested with aliases := (key, ← selection ctx actual) :: nested.aliases}
    else if formal.class_ == .constant && formal.mode == .in_ then
      inputs := (key, ← expression ctx 1024 actual) :: inputs
    else
      errorAt origin .unsupported "expected a signal or constant input parameter"
  return (nested, inputs.reverse, body.statements)

/-- Compile statement sequences without unrolling loops or evaluating actuals early. -/
private def statements (ctx : Context) :
    Nat → List Behavior.Statement → Compile (List Instruction)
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
private def readSet (ctx : Context) : Nat → List Behavior.Statement → Compile (List Nat)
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
private def compileProcess (kernel : Kernel) (pid : ProcessId) : Compile ProcessState := do
  let design := kernel.design
  let some process := design.processes[pid.index]? | errorAt {} .invalidCore "unknown process"
  let program := design.program.behavior
  let ctx : Context := {kernel, pid, owner := process.owner}
  let compileBody (origin : Origin) (body : List Behavior.Statement) : Compile ProcessState := do
    let postponed := process.postponed
    let code ← statements ctx 1024 body
    let ids ← match process.sensitivity with
      | .explicit signals => sensitivity ctx signals
      | .all => readSet ctx 1024 body
      | .absent => return {origin, postponed, body := code}
    return {origin, postponed, body := code ++ [.suspend ids.eraseDups none none]}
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

/-- Compile every process in elaboration order, then freeze the shared
attribute registry for initialization and subsequent simulation cycles. -/
def prepareProcesses (kernel : Kernel) : Result (Kernel × Array ProcessState) := do
  let ids := Array.range kernel.design.processes.size
  let (processes, implicitSignals) ← (ids.mapM fun i => compileProcess kernel ⟨i⟩).run #[]
  return ({kernel with implicitSignals}, processes)

end LeanVHDL.Simulation
