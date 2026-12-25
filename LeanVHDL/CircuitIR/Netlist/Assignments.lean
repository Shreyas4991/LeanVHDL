/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Calls

/-!
# Data and write enables from VHDL statements

Each activation starts with no pending writes. A later assignment to a
signal replaces its pending value without changing a read of that signal.
Branches merge per scalar target. A branch that leaves a target untouched
contributes a disabled write, which distinguishes storage from a total mux.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- A decoded write updates only the selected word. Other words keep any
earlier pending writes, including their enables. -/
private def writeRow (ctx : Context n) (frame : Frame n) (target : Expr)
    (leaves : List Concurrent.SignalLeaf) (enable : Option (Formula n))
    (bits : List (Formula n)) (sources : List Assignment) : Result (Frame n) := do
  let wires ← ctx.wires leaves (read := false)
  if bits.length != wires.length then fail "assignment length mismatch" target.origin
  let mut writes := frame.writes
  for (pin,output) in wires, data in bits do
    let old := writes.find? (·.target == pin)
    let assignments := (old.map (·.assignments)).getD [] ++ sources
    let request : Write n := {target := pin, output, data, assignments}
    let update := enable.map (fun c => combine c request old) |>.getD request
    writes := writes.filter (·.target != pin) ++ [update]
  return {frame with writes}

/-- Build writes for signal assignments and implicit input port expressions. -/
def writeBits (ctx : Context n) (frame : Frame n) (target : Expr)
    (bits : List (Formula n)) (sources : List Assignment) : Result (Frame n) := do
  let design := ctx.checked.design
  let selected := instantiate design ctx.params target
  let rows ← selections ctx (fun e => ctx.bits e frame.locals) design.limits.maxDepth selected
  rows.foldlM (fun acc (test,name) => do
    let row ← Concurrent.selectSignal design ctx.owner name (views := ctx.targets)
    writeRow ctx acc target row.leaves test bits sources) frame

/-- Delay values remain inspectable by the settled evaluator. Synthesis
rejects them before emitting any Verilog. -/
private def assign (ctx : Context n) (frame : Frame n) (target : Expr)
    (mode : Behavior.DelayMode) (transaction : Behavior.Transaction) : Result (Frame n) := do
  let some value := transaction.value | fail "disconnection waveform" target.origin
  let delayFs ← match transaction.after with
    | none => pure 0
    | some after => do
      if after.staticness == .dynamic then fail "dynamic assignment delay" after.origin
      let .number delay ← Concurrent.evaluate ctx.checked.design ctx.owner after
        | fail "delay is not physical time" after.origin
      if delay < 0 then fail "negative assignment delay" after.origin
      pure delay
  writeBits ctx frame target (← ctx.bits value frame.locals) [{target, mode, transaction, delayFs}]

/-- Read the old value before replacing the selected slots of a temporary. -/
private def variableWrite (ctx : Context n) (frame : Frame n) (target value : Expr) :
    Result (Frame n) := do
  let bits ← ctx.bits value frame.locals
  return {frame with locals := ← setVariable ctx frame.locals target bits}

/-- Combine the locally static choices of one case alternative. -/
private def matchesAny (ctx : Context n) (oneHot : Bool) (selector : List (Formula n)) (choices : List Choice)
    (origin : Origin) : Result (Formula n) := do
  let mut tests := []
  for choice in choices do
    match choice with
    | .value value => tests := stateEqual oneHot selector (← ctx.bits value) :: tests
    | .range range =>
      let d := ctx.checked.design
      let values ← iterations d ctx.owner ctx.params range ctx.budget origin
      for v in values do
        let bits ← encodeValue d.program.behavior.library ctx.encoding range.left.type v origin
        tests := stateEqual oneHot selector (bits.map Formula.constant) :: tests
    | _ => fail "expected a discrete or vector case value" origin
  let first :: rest := tests | fail "empty case choice" origin
  return rest.foldl (.binary .or · ·) first

/-- Project a checked pattern onto the two binary levels supported by
synthesis. A wildcard imposes no gate on that selector bit. -/
private def matchPattern (element : TypeId) (selector : List (Formula n))
    (p : Behavior.Matching.Pattern) : Result (Formula n) := do
  if p.length != selector.length then fail "matching choice width differs from selector"
  let lowIndex := if element == Builtin.bit then 0 else Logic.zero.index
  let mut result := none
  for cell in p, bit in selector do
    let lo := cell.contains lowIndex
    let hi := cell.contains (lowIndex + 1)
    if lo && hi then continue
    unless lo || hi do return .constant false
    let term := if hi then bit else Formula.not bit
    result := some (match result with | none => term | some prev => .binary .and prev term)
  return result.getD (.constant true)

/-- The analyzer has already checked case coverage. The final alternative
is the fallback even when its choices enumerate the remaining domain. -/
private def cases (ctx : Context n) (run : List Behavior.Statement → Result (Frame n))
    (frame : Frame n) (matching : Bool) (e : Expr) (arms : List Behavior.Alternative) : Result (Frame n) := do
  let selector ← ctx.bits e frame.locals
  let oneHot := ctx.encoding == .oneHot &&
    (states ctx.checked.design.program.behavior.library e.type).isSome
  let last :: rest := arms.reverse | fail "empty case statement" e.origin
  let mut result ← run last.statements
  let plan ← if matching then
      some <$> Behavior.Matching.compile ctx.checked.design.program.behavior.library e arms
    else pure none
  for arm in rest, i in [:rest.length] do
    let test ← if let some plan := plan then do
        let some (some patterns) := plan.arms[rest.length - i - 1]?
          | fail "invalid matching arm" e.origin
        let tests ← patterns.mapM (matchPattern plan.element selector)
        pure (tests.foldl (.binary .or · ·) (.constant false))
      else matchesAny ctx oneHot selector arm.choices e.origin
    result := merge test (← run arm.statements) result
  return result

/-- Process sequential statements in source order without forwarding a
pending signal write to later reads. Both branches start in the same frame. -/
def statements : Nat → Context n → Frame n → List Behavior.Statement → Result (Frame n)
  | 0, _, _, _ => fail "statement nesting exceeds the design limit"
  | fuel+1, parent, initial, code => do
    let ctx := {parent with invoke := some (invokeFunction parent (statements fuel))}
    let mut frame := initial
    for s in code do
      if frame.result.isSome then break
      let prior := frame
      frame := {frame with exited := none}
      let run := statements fuel ctx frame
      frame ← match s.node with
        | .null_ | .assignSignal _ _ .unaffected => pure frame
        | .assignSignal target mode (.transactions [t]) => assign ctx frame target mode t
        | .assignVariable target value => variableWrite ctx frame target value
        | .return_ none => pure {frame with result := some []}
        | .return_ (some e) => do
          pure {frame with result := some (← ctx.bits e frame.locals)}
        | .call id args =>
          if s.receiver.isSome then fail "protected call in RTL" s.origin
          else invokeProcedure ctx (statements fuel) frame id args s.origin
        | .branch condition yes no => do
          let c ← ctx.bit condition frame.locals
          pure (merge c (← run yes) (← run no))
        | .case_ matching e arms => cases ctx run frame matching e arms
        | .loop_ _ (.for_ id range) body => do
          let values ← iterations ctx.checked.design ctx.owner ctx.params range ctx.budget s.origin
          let budget := ctx.budget / max 1 values.length
          values.foldlM (fun acc value =>
            statements fuel {ctx with params := (id,value) :: ctx.params, budget} acc body) frame
        | .wait .. => fail "process must have a combinational sensitivity list or a clock edge" s.origin
        | _ => fail "stateful, effectful or unsupported process body" s.origin
      frame := prior.resume frame
    return frame

end LeanVHDL.CircuitIR.Netlist.Lowering
