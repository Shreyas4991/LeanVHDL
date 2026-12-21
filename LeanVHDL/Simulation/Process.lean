/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Bindings
import LeanVHDL.Simulation.Execute
import LeanVHDL.Simulation.Projection
import LeanVHDL.Simulation.TextIO.Compile

/-!
# Compiling VHDL processes for simulation

Process compilation binds signal references and driver IDs in the elaborated
hierarchy. The resulting instructions retain loop bodies, procedure calls and
waits so execution can resume at the next statement after a suspension.

Signal parameters designate the caller's signals. Local declarations,
variable parameters and loop bounds are evaluated when control reaches
them. A function call uses the same statement compiler as a process.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

open Compiler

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
    liftM <| selectionValue source.assemble values expr.origin

/-- Evaluate a predefined operator. BIT and BOOLEAN have short-circuit
semantics for AND, NAND, OR and NOR (VHDL-2008 §9.2.2). -/
private def operation (library : Library) (op : String) (domain result : TypeId)
    (args : List ReadValue) (origin : Origin) (bounds : Option Numeric.Indexing) :
    ReadValue := fun values locals => do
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
  if Numeric.handles op domain result then
    match Numeric.evaluate op domain result operands bounds with
    | .error message => errorAt origin .invalidLiteral s!"NUMERIC_STD.{op}: {message}"
    | .ok outcome =>
      if let some message := outcome.message then
        recordMessage values.now (if outcome.kind == .reportError then .report else .assertion)
          (if outcome.kind == .warning then .warning else .error) message origin
      return outcome.value
  let some value := evalOperation library op domain result operands
    | errorAt origin .invalidLiteral s!"cannot evaluate operation '{op}'"
  return value

/-- A delay must be an exact, nonnegative number of femtoseconds. -/
private def delay (read : CompileRead) (ctx : Context) (e : Expr) :
    Compile (Snapshot → Locals → Runtime Nat) := do
  let duration ← read ctx e
  return fun values locals => do
    let .number n ← duration values locals
      | errorAt e.origin .typeMismatch "expected a physical delay"
    let some duration := Duration.ofRat? n .fs
      | errorAt e.origin .invalidLiteral "expected a nonnegative whole number of femtoseconds"
    return duration.timeFs

/-- Capture each waveform once, then project its transactions onto the driver
of each scalar element. Array positions follow the target’s declared direction. -/
private def assignment (read : CompileRead) (ctx : Context) (target : Expr) (mode : Behavior.DelayMode)
    (elements : List Behavior.Transaction) (rhsOwner : InstanceId) : Compile Instruction := do
  let design := ctx.kernel.design
  let selected ← selection ctx target
  let indices ← driverIndices ctx selected target.origin
  let inputs ← elements.mapM fun tx => do
    let some value := tx.value
      | errorAt target.origin .unsupported "disconnection transactions are pending"
    return (← read {ctx with owner := rhsOwner} value, ← tx.after.mapM (delay read ctx))
  let reject : Option (Snapshot → Locals → Runtime Nat) ← match mode with
    | .transport => pure (some (fun _ _ => pure 0))
    | .inertial limit => limit.mapM (delay read ctx)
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

/-- Compile locally static choices once. Null ranges match nothing, and a
validated others choice can only appear in the final alternative. -/
private def caseChoice (ctx : Context) (choice : Choice) : Result (Value → Bool) := do
  match choice with
  | .others => return fun _ => true
  | .value e =>
    let value ← Concurrent.evaluate ctx.kernel.design ctx.owner e
    return (· == value)
  | .range range =>
    let bounds ← Concurrent.evaluateBounds ctx.kernel.design ctx.owner range
    let some left := rank? bounds.left | errorAt range.left.origin .typeMismatch "non-discrete bound"
    let some right := rank? bounds.right | errorAt range.right.origin .typeMismatch "non-discrete bound"
    return fun v => (rank? v).any fun n =>
      if bounds.direction == .to then left ≤ n && n ≤ right else right ≤ n && n ≤ left
  | .field _ => errorAt {} .invalidCore "record field used as a case choice"

/-- Compile statement sequences without unrolling loops or evaluating actuals early. -/
private def statements (read : CompileRead) (ctx : Context) :
    Nat → List Behavior.Statement → Compile (List Instruction)
  | 0, body => errorAt (body.head?.map (·.origin) |>.getD {}) .unsupported
      "simulation statements exceed depth limit"
  | fuel + 1, body => do
    let mut code : Array Instruction := #[]
    for stmt in body do
      match stmt.node with
      | .null_ | .assignSignal _ _ .unaffected => continue
      | .assignSignal target mode (.transactions elements) =>
        code := code.push (← assignment read ctx target mode elements ctx.owner)
      | .assignVariable target value =>
        let dest ← variableTarget read ctx target
        let rhs ← read ctx value
        code := code.push (.store fun snapshot locals => do
          let write ← dest snapshot locals
          liftM <| write (← rhs snapshot locals) locals)
      | .assert_ condition message severity =>
        code := code.push (.emit (some (← read ctx condition)) (← message.mapM (read ctx))
          (← severity.mapM (read ctx)) stmt.origin)
      | .report message severity =>
        code := code.push (.emit none (some (← read ctx message))
          (← severity.mapM (read ctx)) stmt.origin)
      | .case_ selector alternatives =>
        let arms ← alternatives.mapM fun alternative => do
          let tests ← liftM <| alternative.choices.mapM (caseChoice ctx)
          let block ← statements read ctx fuel alternative.statements
          return ((fun value => tests.any (· value)), block)
        code := code.push (.caseOf (← read ctx selector) arms selector.origin)
      | .branch condition yes no =>
        code := code.push (.branch (← read ctx condition)
          (← statements read ctx fuel yes) (← statements read ctx fuel no))
      | .wait signals condition timeout =>
        let library := ctx.kernel.design.program.behavior.library
        let watched := if signals.isEmpty then
            condition.toList.flatMap (Concurrent.expressionSignals library 1024)
          else signals
        let ids ← sensitivity ctx watched
        let test ← condition.mapM (read ctx)
        code := code.push (.suspend ids.eraseDups test (← timeout.mapM (delay read ctx)))
      | .loop_ scope scheme nested =>
        let inner := match scheme with
          | .for_ id _ => {ctx with loopParameters := id :: ctx.loopParameters}
          | _ => ctx
        let block ← statements read inner fuel nested
        match scheme with
        | .forever => code := code.push (.repeatLoop scope none block)
        | .while_ condition =>
          code := code.push (.repeatLoop scope (some (← read ctx condition)) block)
        | .for_ id range =>
          let left ← read ctx range.left
          let right ← read ctx range.right
          let mut direction := range.direction
          if let some key := range.directionOf then
            let some actual := (ctx.objects.lookup key).bind (·.indices.head?)
              | errorAt stmt.origin .unsupported "formal RANGE lacks actual bounds"
            if actual.direction == .downto then
              direction := if direction == .to then .downto else .to
          let bounds := fun values locals => do
            let a ← left values locals
            let b ← right values locals
            return Concurrent.Bounds.mk a b direction
          code := code.push (.forLoop scope id bounds block)
      | .next_ scope condition =>
        code := code.push (.transfer scope true (← condition.mapM (read ctx)))
      | .exit_ scope condition =>
        code := code.push (.transfer scope false (← condition.mapM (read ctx)))
      | .return_ value =>
        code := code.push (.return_ (← value.mapM (read ctx)))
      | .call id args =>
        let library := ctx.kernel.design.program.behavior.library
        if let some name := textIOName? library id then
          code := code.push (← TextIO.procedure read ctx name args stmt.origin)
          continue
        if let some action := environmentProcedure? library id then
          let status ← match args with
            | [] => pure none
            | [arg] =>
              -- The built-in has no call frame to check its INTEGER formal.
              let sid := library.types[Builtin.integer.index]!.firstSubtype
              some <$> read ctx {arg with term := .checkSubtype sid arg}
            | _ => errorAt stmt.origin .invalidCore "invalid STD.ENV argument count"
          code := code.push (.terminate action status stmt.origin)
          continue
        let sub ← subprogram read ctx id args stmt.origin
        let block ← statements read sub.context fuel sub.body.statements
        code := code.push (.call sub.enter block)
      | _ => errorAt stmt.origin .unsupported "unsupported sequential statement during simulation"
    return code.toList

/-- Query the actual bounds of a formal even when its declared array type
has no constraint. Nonlocal bounds are specialized by the elaborator. -/
private def boundAttribute (ctx : Context) (base : Expr) (name : String) (e : Expr) :
    Result Value := do
  let some subtype := valueBounds? ctx base
    | return ← Concurrent.evaluate ctx.kernel.design ctx.owner e
  let dimension ← match e.term with
    | .attribute_ _ _ [arg] =>
      let some n := staticValue ctx.kernel.design.program.behavior.library arg >>= rank?
        | errorAt arg.origin .invalidCore "array dimension must be static"
      pure (n.toNat - 1)
    | _ => pure 0
  let some bounds := subtype.indices[dimension]?.orElse fun _ => subtype.scalarRange
    | errorAt e.origin .unsupported "object bounds are unavailable"
  match name with
  | "left" => return bounds.left
  | "right" => return bounds.right
  | "ascending" => return boolValue (bounds.direction == .to)
  | "low" => return if bounds.direction == .to then bounds.left else bounds.right
  | "high" => return if bounds.direction == .to then bounds.right else bounds.left
  | "length" =>
    let some n := bounds.length | errorAt e.origin .typeMismatch "expected discrete bounds"
    return .number (Rat.ofInt n)
  | _ => errorAt e.origin .unsupported "unknown bound attribute"

/-- Format the supported scalar IMAGE attributes as VHDL STRING values.
Character literals retain their quotes and ordinary identifiers use lower case. -/
private def scalarImage (library : Library) (type : TypeId) (value : Value) (origin : Origin) :
    Result Value := do
  let text ← match library.types[type.index]!.shape, value with
    | .enumeration entries, .enumeration i => do
      let some literal := entries[i]? | errorAt origin .invalidLiteral "invalid IMAGE argument"
      match literal with
      | .identifier (.basic name) => pure name.toLower
      | _ => pure literal.spelling
    | .integer, .number n => do
      unless n.den == 1 do errorAt origin .typeMismatch "nonintegral integer IMAGE argument"
      pure (toString n.num)
    | .physical _, .number n => do
      unless type == Builtin.time do
        errorAt origin .unsupported "IMAGE of a user-defined physical type"
      unless n.den == 1 do errorAt origin .typeMismatch "fractional femtoseconds in TIME'IMAGE"
      pure s!"{n.num} fs"
    | _, _ => errorAt origin .unsupported "unsupported scalar IMAGE argument"
  return .array (text.toList.map fun ch => .enumeration ch.toNat)

/-- The runtime value of a matrix stores elements in a flat list. Recover
the lengths separately for operations that distinguish equal-size shapes.
An open result without a concrete shape cannot be compared safely. -/
private def arrayLengths (ctx : Context) (e : Expr) : Result (List Nat) := do
  let design := ctx.kernel.design
  let some subtype := (valueBounds? ctx e).orElse fun _ =>
      (Concurrent.inferExpressionSubtype design ctx.owner e).toOption
    | errorAt e.origin .unsupported "array expression has no known dimensions"
  let .array dimensions _ := design.program.behavior.library.types[e.type.index]!.shape
    | errorAt e.origin .invalidCore "expected an array type"
  let some lengths := subtype.indices.mapM Concurrent.Bounds.length
    | errorAt e.origin .invalidCore "array has non-discrete bounds"
  unless lengths.length == dimensions.length do
    errorAt e.origin .unsupported "array expression has unconstrained dimensions"
  return lengths

/-- Predefined matrix equality pairs elements by position in each
dimension. Two null arrays of the same type are equal even if different
dimensions make them null (§§5.3.2 and 9.2.3). -/
private def matrixEquality (ctx : Context) (op : String) (left right : Expr)
    (a b : ReadValue) : Result ReadValue := do
  let ls ← arrayLengths ctx left
  let rs ← arrayLengths ctx right
  let comparable := ls == rs || (ls.contains 0 && rs.contains 0)
  return fun snapshot locals => do
    let x ← a snapshot locals
    let y ← b snapshot locals
    return boolValue ((comparable && x == y) == (op == "="))

/-- Bind signal references to live object slots. Only immutable references may
use the elaboration evaluator's initial values. -/
private def expression (ctx : Context) :
    Nat → Expr → Compile ReadValue
  | 0, e => errorAt e.origin .unsupported "simulation expression exceeds depth limit"
  | fuel + 1, e => do
    let design := ctx.kernel.design
    let owner := ctx.owner
    let library := design.program.behavior.library
    let shape := library.types[e.type.index]?.map NominalType.shape
    let composite := shape.any fun t => t matches .array .. | .record ..
    unless scalar library e.type || composite || isLine library e.type do
      errorAt e.origin .unsupported "expected a scalar, array or record expression"
    match e.term with
    | .literal value => return fun _ _ => pure value
    | .reference id =>
      if let .object obj ← Behavior.binding library id then
        if obj.parameterClass.getD obj.class_ == .signal then
          return ← readSignal ctx e
        if (ctx.objects.lookup id).isSome || ctx.loopParameters.contains id then
          return fun _ locals => do
            let some value := locals.lookup id
              | errorAt e.origin .invalidCore "unbound local object"
            return value
        unless [.constant, .generic_, .loopParameter].contains obj.class_ do
          errorAt e.origin .unsupported "shared variables are not supported"
      let value ← Concurrent.evaluate design owner e
      return fun _ _ => pure value
    | .dereference base =>
      unless isLine library base.type do
        errorAt e.origin .unsupported "only STD.TEXTIO.LINE can be dereferenced"
      let load ← expression ctx fuel base
      return fun snapshot locals => do
        let value ← load snapshot locals
        if value == .null_ then errorAt e.origin .typeMismatch "dereference of a null LINE"
        return value
    | .field base _ | .index base _ | .slice base _ =>
      if let some id := denotedObject base then
        if let some (.object obj) := library.bindings[id.index]?.join then
          if obj.parameterClass.getD obj.class_ == .signal then return ← readSignal ctx e
      let load ← expression ctx fuel base
      let select ← selectionStep (fun c => expression c fuel) ctx e
      return fun snapshot locals => do
        let value ← load snapshot locals
        let step ← select snapshot locals
        liftM <| step.select value e.origin
    | .attribute_ (.subtype _) "image" [arg] =>
      let read ← expression ctx fuel arg
      return fun snapshot locals => do
        liftM <| scalarImage library arg.type (← read snapshot locals) e.origin
    | .attribute_ (.subtype _) name _ =>
      unless ["left", "right", "high", "low", "ascending", "length"].contains name do
        errorAt e.origin .unsupported "unsupported simulation subtype attribute"
      let value ← Concurrent.evaluate design owner e
      return fun _ _ => pure value
    | .attribute_ (.value base) name _ =>
      -- A function result passed to an unconstrained formal can acquire
      -- its length only at run time. No direction or origin is needed.
      if name == "length" && ((base.term matches .dereference _) ||
          (valueBounds? ctx base).any (·.indices.isEmpty)) then
        let load ← expression ctx fuel base
        return fun snapshot locals => do
          let .array items ← load snapshot locals
            | errorAt e.origin .typeMismatch "expected an array value"
          return .number items.length
      if ["left", "right", "high", "low", "ascending", "length"].contains name then
        let value ← boundAttribute ctx base name e
        return fun _ _ => pure value
      if isImplicitSignal e then return ← readSignal ctx e
      if name == "driving_value" then
        let selected ← selection ctx base
        let vector := !selected.subtype.indices.isEmpty
        let indices ← driverIndices ctx selected e.origin
        return fun snapshot _ => liftM <| selectionValue vector (indices.map (snapshot.drivers[·]!)) e.origin
      let source ← observe ctx fuel base
      return ← historyAttribute source.slots source.assemble name e.origin
    | .aggregate items =>
      -- Analysis orders record associations by field and expands each
      -- choice. Evaluate the expression separately for each field (§9.3.3.2).
      if let some (.record _) := shape then
        let reads ← items.mapM (fun item => expression ctx fuel item.value)
        let subtype ← Concurrent.specialize design owner (e.subtype.getD library.types[e.type.index]!.firstSubtype)
        return fun snapshot locals => do
          let value := Value.record (← reads.mapM (· snapshot locals))
          checkValue ctx subtype e.origin value
          return value
      if items.all (·.choices.isEmpty) then
        let reads ← items.mapM (fun item => expression ctx fuel item.value)
        return fun snapshot locals => do return .array (← reads.mapM (· snapshot locals))
      if items.any (·.value.staticness == .dynamic) then
        errorAt e.origin .unsupported "dynamic named aggregate in simulation"
      let value ← Concurrent.evaluate design owner e
      return fun _ _ => pure value
    | .call callee arguments =>
      if let .declaration id := callee then
        if let some name := textIOName? library id then
          return ← TextIO.function (fun c => expression c fuel) ctx name arguments e.origin
        if isNow library id then
          unless arguments.isEmpty && e.type == Builtin.time do
            errorAt e.origin .invalidCore "invalid STD.STANDARD.NOW profile"
          return fun snapshot _ => pure (.number snapshot.now.timeFs)
      let primitive ← match callee with
        | .primitive op => pure (some op)
        | .declaration id => do
          let .callable signature ← Behavior.binding library id
            | errorAt e.origin .invalidCore "missing subprogram binding"
          if !signature.pure_ && signature.primitive.isNone then
            errorAt e.origin .unsupported "impure function calls require side-effect handling"
          pure signature.primitive
      let some op := primitive | do
        let .declaration id := callee | errorAt e.origin .invalidCore "missing function declaration"
        let read := fun c => expression c fuel
        let sub ← subprogram read ctx id arguments e.origin
        let code ← statements read sub.context 1024 sub.body.statements
        let sid := e.subtype.getD library.types[e.type.index]!.firstSubtype
        let result ← Concurrent.specialize design owner sid
        return fun snapshot locals => do
          let value ← runFunction sub.enter code sub.body.origin snapshot locals
          checkValue ctx result e.origin value
          return value
      if ["rising_edge", "falling_edge"].contains op then
        let [arg] := arguments | errorAt e.origin .invalidCore "expected a clock argument"
        let [slot] := (← observe ctx fuel arg).slots
          | errorAt e.origin .typeMismatch "expected a scalar clock signal"
        return edgeTest slot arg.type (op == "rising_edge") e.origin
      let args ← arguments.mapM (expression ctx fuel)
      let domain := operationDomain arguments e.type
      if op == "=" || op == "/=" then
        if let .array (_ :: _ :: _) _ := library.types[domain.index]!.shape then
          let [left, right] := arguments | errorAt e.origin .invalidCore "expected two operands"
          let [a, b] := args | errorAt e.origin .invalidCore "expected two readers"
          return ← matrixEquality ctx op left right a b
      let mut bounds := none
      if ["find_leftmost", "find_rightmost"].contains op then
        if let some arg := arguments.head? then
          let actual := (valueBounds? ctx arg).orElse fun _ =>
            (Concurrent.inferExpressionSubtype design owner arg).toOption
          if let some range := actual.bind (·.indices.head?) then
            if let some left := rank? range.left then
              bounds := some ({left, ascending := range.direction == .to} : Numeric.Indexing)
      return operation library op domain e.type args e.origin bounds
    | .convert target inner =>
      -- The analyzer has already checked that the types are closely related.
      let read ← expression ctx fuel inner
      let subtype ← Concurrent.specialize design owner (e.subtype.getD library.types[target.index]!.firstSubtype)
      return fun snapshot locals => do
        let value := convertValue library target (← read snapshot locals)
        if scalar library target || !subtype.indices.isEmpty then checkValue ctx subtype e.origin value
        return value
    | .checkSubtype sid inner | .qualify sid inner =>
      let read ← expression ctx fuel inner
      let subtype ← Concurrent.specialize design owner sid
      -- A flat value alone cannot distinguish a 2×3 matrix from a 3×2
      -- matrix. Keep the source dimensions until the assignment runs.
      let checkShape ← if subtype.indices.length > 1 then do
          let lengths ← arrayLengths ctx inner
          pure (subtype.indices.mapM Concurrent.Bounds.length == some lengths)
        else pure true
      return fun values locals => do
        let value ← read values locals
        unless checkShape do errorAt e.origin .typeMismatch "array dimensions do not match target lengths"
        checkValue ctx subtype e.origin value
        return value
    | _ => errorAt e.origin .unsupported "unsupported simulation expression"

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
      | .assert_ _ message severity =>
        ids := (← reads (message.toList ++ severity.toList)) ++ ids
      | .report message severity =>
        ids := (← reads (message :: severity.toList)) ++ ids
      | .assignVariable target value =>
        ids := (← reads [target, value]) ++ ids
      | .next_ _ condition | .exit_ _ condition =>
        ids := (← reads condition.toList) ++ ids
      | .case_ selector alternatives =>
        let branches := alternatives.flatMap (·.statements)
        ids := (← reads [selector]) ++ (← readSet ctx fuel branches) ++ ids
      | .loop_ _ scheme nested =>
        let bounds := match scheme with
          | .for_ _ range => [range.left, range.right]
          | .while_ condition => [condition]
          | .forever => []
        ids := (← reads bounds) ++ (← readSet ctx fuel nested) ++ ids
      | .call id args =>
        if nativeProcedure library id then
          ids := (← reads args) ++ ids
          continue
        let sub ← subprogram (fun c => expression c 1024) ctx id args stmt.origin
        let init := sub.initializers.flatMap (Concurrent.expressionSignals library 1024)
        ids := (← sensitivity sub.context init) ++
          (← readSet sub.context fuel sub.body.statements) ++ ids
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
  let read := fun c => expression c 1024
  let compileBody (ctx : Context) (locals : Locals) (origin : Origin)
      (body : List Behavior.Statement) : Compile ProcessState := do
    let postponed := process.postponed
    let code ← statements read ctx 1024 body
    let ids ← match process.sensitivity with
      | .explicit signals => sensitivity ctx signals
      | .all => readSet ctx 1024 body
      | .absent => return {origin, postponed, locals, body := code}
    return {origin, postponed, locals, body := code ++ [.suspend ids.eraseDups none none]}
  match process.code with
  | .body scope =>
    let some body := program.bodies.find? (·.scope == scope)
      | errorAt {} .invalidCore "missing process body"
    let (nested, locals) ← processLocals ctx
    compileBody nested locals body.origin body.statements
  | .equivalent stmt guard =>
    if guard.isSome then errorAt stmt.origin .unsupported "guarded assignments are pending"
    compileBody ctx [] stmt.origin [stmt]
  | .association _ target actual =>
    let .explicit signals := process.sensitivity
      | errorAt target.origin .invalidCore "missing association sensitivity"
    let inputs ← sensitivity {ctx with owner := actual.owner} signals
    let assign ← assignment read ctx target .transport [{value := actual.expression}] actual.owner
    return {origin := target.origin, body := [assign, .suspend inputs.eraseDups none none]}

/-- Compile every process in elaboration order, then freeze the shared
attribute registry for initialization and subsequent simulation cycles. -/
def prepareProcesses (kernel : Kernel) : Result (Kernel × Array ProcessState) := do
  let ids := Array.range kernel.design.processes.size
  let (processes, implicitSignals) ← (ids.mapM fun i => compileProcess kernel ⟨i⟩).run #[]
  return ({kernel with implicitSignals}, processes)

end LeanVHDL.Simulation
