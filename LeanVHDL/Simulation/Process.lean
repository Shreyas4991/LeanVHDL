/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.Simulation.Basic

/-!
# Scalar process execution

A process activation evaluates expressions against the current signal values and
schedules assignments for the next delta. Preparing the activation resolves the
instance-specific signal and driver IDs once, including in both arms of a branch.

Concurrent assignments, sensitivity-list processes and implicit port assignments
share the same scheduling rule. A final unconditional wait suspends the process
until an event on its wait list, or forever if that list is empty.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- A scalar expression bound to its elaborated instance. -/
private abbrev ReadValue := Values → Result Value

/-- Resolve an entire scalar signal. Composite selections require separate routing. -/
private def signalId (design : Concurrent.Design) (owner : InstanceId) (expr : Expr) :
    Result ObjectId := do
  let selected ← Concurrent.selectSignal design owner expr
  let [leaf] := selected.leaves | errorAt expr.origin .unsupported "expected a scalar signal"
  unless leaf.path.isEmpty do
    errorAt expr.origin .unsupported "simulation of composite signal elements is pending"
  return leaf.object

/-- Evaluate a predefined scalar operator. BIT and BOOLEAN have short-circuit
semantics for AND, NAND, OR and NOR (VHDL-2008 §9.2.2). -/
private def operation (library : Library) (op : String) (domain result : TypeId)
    (args : List ReadValue) (origin : Origin) : ReadValue := fun values => do
  let operands ← match args with
    | [left, right] => do
      let x ← left values
      if domain == Builtin.bit || domain == Builtin.boolean then
        if (x == boolValue false && (op == "and" || op == "nand")) ||
            (x == boolValue true && (op == "or" || op == "nor")) then
          pure [x, x]
        else pure [x, ← right values]
      else pure [x, ← right values]
    | _ => args.mapM (· values)
  let some value := evalOperation library op domain result operands
    | errorAt origin .invalidLiteral s!"cannot evaluate scalar operation '{op}'"
  return value

/-- Bind signal references to live object slots. Only immutable references may
use the elaboration evaluator's initial values. -/
private def expression (design : Concurrent.Design) (owner : InstanceId) :
    Nat → Expr → Result ReadValue
  | 0, e => errorAt e.origin .unsupported "simulation expression exceeds depth limit"
  | fuel + 1, e => do
    let library := design.program.behavior.library
    unless scalar library e.type do
      errorAt e.origin .unsupported "simulation requires scalar expressions"
    match e.term with
    | .literal value => return fun _ => .ok value
    | .reference id =>
      if let .object obj ← Behavior.binding library id then
        if obj.class_ == .signal then
          let oid ← signalId design owner e
          return fun values => do
            let some value := values[oid.index]?.join
              | errorAt e.origin .invalidCore "signal has no current value"
            return value
        unless [.constant, .generic_, .loopParameter].contains obj.class_ do
          errorAt e.origin .unsupported "mutable process objects require execution frames"
      let value ← Concurrent.evaluate design owner e
      return fun _ => .ok value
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
        errorAt e.origin .unsupported "edge detection requires signal history"
      let args ← arguments.mapM (expression design owner fuel)
      return operation library op (arguments.head?.map (·.type) |>.getD e.type) e.type args e.origin
    | .checkSubtype sid inner | .qualify sid inner =>
      let read ← expression design owner fuel inner
      let subtype ← Concurrent.specialize design owner sid
      return fun values => do
        let value ← read values
        unless Concurrent.valueInSubtype library 1024 subtype value do
          errorAt e.origin .typeMismatch "simulation value violates its subtype"
        return value
    | _ => errorAt e.origin .unsupported "unsupported simulation expression"

/-- Select the unique driver of this process and target. The last assignment
to it in the current activation determines the next transaction. -/
private def assignment (design : Concurrent.Design) (pid : ProcessId)
    (target : Expr) (rhs : Concurrent.BoundExpr) : Result Activation := do
  let oid ← signalId design design.processes[pid.index]!.owner target
  let some index := design.drivers.findIdx? (fun d => d.process == pid && d.target.object == oid)
    | errorAt target.origin .invalidDriver "missing driver for the assignment"
  let read ← expression design rhs.owner 1024 rhs.expression
  return fun values pending => do
    let value ← read values
    unless Concurrent.valueInSubtype design.program.behavior.library 1024
        design.objects[oid.index]!.subtype value do
      errorAt target.origin .typeMismatch "assigned value violates the signal subtype"
    return pending.insert index value

/-- A statically zero delay still schedules a transaction at the next delta. -/
private def requireZero (design : Concurrent.Design) (owner : InstanceId)
    (delay : Option Expr) : Result Unit := do
  if let some e := delay then
    if e.staticness == .dynamic || (← Concurrent.evaluate design owner e) != .number 0 then
      errorAt e.origin .unsupported "simulation currently requires a static zero delay"

/-- Prepare the statement sequence between successive suspensions. -/
private def statements (design : Concurrent.Design) (pid : ProcessId) :
    Nat → List Behavior.Statement → Result Activation
  | 0, body => errorAt (body.head?.map (·.origin) |>.getD {}) .unsupported
      "simulation statements exceed depth limit"
  | fuel + 1, body => do
    let owner := design.processes[pid.index]!.owner
    let mut actions : Array Activation := #[]
    for stmt in body do
      match stmt.node with
      | .null_ | .assignSignal _ _ .unaffected => continue
      | .assignSignal target mode (.transactions elements) =>
        let [transaction] := elements
          | errorAt stmt.origin .unsupported "multi-transaction waveforms require timed simulation"
        let some value := transaction.value
          | errorAt stmt.origin .unsupported "disconnection transactions are pending"
        if let .inertial rejection := mode then requireZero design owner rejection
        requireZero design owner transaction.after
        actions := actions.push (← assignment design pid target {owner, expression := value})
      | .branch condition yes no =>
        let test ← expression design owner 1024 condition
        let thenAction ← statements design pid fuel yes
        let elseAction ← statements design pid fuel no
        actions := actions.push fun values pending => do
          if (← test values) == boolValue true then thenAction values pending
          else elseAction values pending
      | .wait .. => errorAt stmt.origin .unsupported "only a final wait or wait on is supported"
      | _ => errorAt stmt.origin .unsupported "unsupported sequential statement during simulation"
    return fun values pending => actions.foldlM (fun acc action => action values acc) pending

/-- Infer the read set of the supported statements in a `process(all)`. -/
private def readSet (library : Library) (body : List Behavior.Statement) : List Expr :=
  body.flatMap fun stmt =>
    match Concurrent.equivalentSensitivity library stmt none with
    | .explicit signals => signals
    | _ => []

/-- Prepare one process and bind its wake-up signals in the lexical scope
where the expressions were written. A port actual belongs to its caller. -/
def prepareProcess (design : Concurrent.Design) (pid : ProcessId) :
    Result (Activation × List ObjectId) := do
  let some process := design.processes[pid.index]? | errorAt {} .invalidCore "unknown process"
  let program := design.program.behavior
  let owner := process.owner
  let compileBody (origin : Origin) (body : List Behavior.Statement) := do
    if process.postponed then errorAt origin .unsupported "postponed processes are pending"
    let (body, signals) ← match process.sensitivity with
      | .explicit signals => pure (body, signals)
      | .all => pure (body, readSet program.library body)
      | .absent => do
        let some last := body.getLast? | errorAt origin .unsupported "empty unsensitized process"
        let .wait signals none none := last.node
          | errorAt last.origin .unsupported "process requires a final unconditional wait or wait on"
        pure (body.dropLast, signals)
    let action ← statements design pid 1024 body
    let inputs ← signals.mapM (signalId design owner)
    return (action, inputs.eraseDups)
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
    let inputs ← signals.mapM (signalId design actual.owner)
    return (← assignment design pid target actual, inputs.eraseDups)

end LeanVHDL.Simulation
