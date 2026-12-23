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

/-- Fold identical data arms and the common positive and negative enables. -/
def mux (c x y : Formula n) : Formula n :=
  if x == y then x else
  match x, y with
  | .constant true, .constant false => c
  | .constant false, .constant true => .not c
  | _, _ => .choose c x y

/-- Select the last data value and write enable independently. Missing
writes hold the old state and impose no constraint on the data input. -/
private def combine (c : Formula n) (x : Write n) (other : Option (Write n)) : Write n :=
  match other with
  | none => {x with enable := mux c x.enable (.constant false)}
  | some y => Id.run do
    let sources := (x.assignments ++ y.assignments).eraseDups
    if let .read i _ := x.data then
      if i == x.target then
        return {y with enable := mux c (.constant false) y.enable, assignments := sources}
    if let .read i _ := y.data then
      if i == y.target then
        return {x with enable := mux c x.enable (.constant false), assignments := sources}
    let data := if x.data == y.data then x.data else Formula.choose c x.data y.data
    return {x with
      data, enable := mux c x.enable y.enable,
      assignments := sources}

/-- Join both continuations. A temporary is usable only if both arms
establish its value. This rules out hidden state in a local variable. -/
private def merge (c : Formula n) (yes no : Frame n) : Frame n := Id.run do
  let mut writes := yes.writes.map fun x =>
    combine c x (no.writes.find? (·.target == x.target))
  for y in no.writes do
    unless yes.writes.any (·.target == y.target) do
      writes := writes ++ [{y with enable := mux c (.constant false) y.enable}]
  let mut locals := []
  for (id,xs) in yes.locals do
    if let some ys := no.locals.lookup id then
      if xs.length == ys.length then
        let bits := xs.zipWith (fun x y => do pure (mux c (← x) (← y))) ys
        locals := (id,bits) :: locals
  let result := do
    let xs ← yes.result
    let ys ← no.result
    guard (xs.length == ys.length)
    pure (xs.zipWith (mux c) ys)
  let partialReturn := yes.partialReturn || no.partialReturn ||
    (result.isNone && (yes.result.isSome || no.result.isSome))
  return {writes, locals, result, partialReturn}

/-- A decoded write updates only the selected word. Other words keep any
earlier pending writes, including their enables. -/
private def writeRow (ctx : Context n) (frame : Frame n) (target : Expr)
    (leaves : List Concurrent.SignalLeaf) (enable : Option (Formula n))
    (bits : List (Formula n)) (sources : List Assignment) : Result (Frame n) := do
  if bits.length != leaves.length then fail "assignment length mismatch" target.origin
  let mut writes := frame.writes
  for leaf in leaves, data in bits do
    let pin ← ctx.pin leaf
    let output := (← view ctx.checked leaf).info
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
  let selected := ctx.target (instantiate design ctx.params target)
  if let .index base [i] := selected.term then
    if i.staticness == .dynamic then
      let rows ← decodeRows ctx (fun e => ctx.bits e frame.locals) base i
      return ← rows.foldlM (fun acc (en, leaves) =>
        writeRow ctx acc target leaves (some en) bits sources) frame
  let row ← Concurrent.selectSignal design ctx.owner selected
  writeRow ctx frame target row.leaves none bits sources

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
private def matchesAny (ctx : Context n) (selector : List (Formula n)) (choices : List Choice)
    (origin : Origin) : Result (Formula n) := do
  let mut tests := []
  for choice in choices do
    let .value value := choice | fail "expected a discrete or vector case value" origin
    tests := equalBits selector (← ctx.bits value) :: tests
  let first :: rest := tests | fail "empty case choice" origin
  return rest.foldl (.binary .or · ·) first

/-- The analyzer has already checked case coverage. The final alternative
is the fallback even when its choices enumerate the remaining domain. -/
private def cases (ctx : Context n) (run : List Behavior.Statement → Result (Frame n))
    (frame : Frame n) (e : Expr) (arms : List Behavior.Alternative) : Result (Frame n) := do
  let selector ← ctx.bits e frame.locals
  let last :: rest := arms.reverse | fail "empty case statement" e.origin
  let mut result ← run last.statements
  for arm in rest do
    let test ← matchesAny ctx selector arm.choices e.origin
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
      let run := statements fuel ctx frame
      frame ← match s.node with
        | .null_ | .assignSignal _ _ .unaffected => pure frame
        | .assignSignal target mode (.transactions [t]) => assign ctx frame target mode t
        | .assignVariable target value => variableWrite ctx frame target value
        | .return_ (some e) => do
          pure {frame with result := some (← ctx.bits e frame.locals)}
        | .call id args =>
          if s.receiver.isSome then fail "protected call in RTL" s.origin
          else invokeProcedure ctx (statements fuel) frame id args s.origin
        | .branch condition yes no => do
          let c ← ctx.bit condition frame.locals
          pure (merge c (← run yes) (← run no))
        | .case_ e arms => cases ctx run frame e arms
        | .loop_ _ (.for_ id range) body => do
          let values ← iterations ctx.checked.design ctx.owner ctx.params range ctx.budget s.origin
          let budget := ctx.budget / max 1 values.length
          values.foldlM (fun acc value =>
            statements fuel {ctx with params := (id,value) :: ctx.params, budget} acc body) frame
        | .wait .. => fail "process must have a combinational sensitivity list or a clock edge" s.origin
        | _ => fail "stateful, effectful or unsupported process body" s.origin
      if frame.partialReturn then fail "function branches must return matching widths on all paths" s.origin
    return frame

end LeanVHDL.CircuitIR.Netlist.Lowering
