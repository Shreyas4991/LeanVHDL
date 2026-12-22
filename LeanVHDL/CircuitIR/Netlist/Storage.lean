/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Assignments

/-!
# Latches and clocked storage in a Boolean netlist

An incomplete write in a level-sensitive process describes a transparent
latch. A write under a recognized edge describes a flip-flop. The two
cases have different update rules, but share the same data and enable
equations. Clock and asynchronous reset polarities refer to net identities.
-/

namespace LeanVHDL.CircuitIR.Netlist

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- A control input and the level that asserts it. -/
structure Control (n : Nat) where
  /-- Index of the control signal after collapsing aliases. -/
  pin : Fin n
  /-- True for active high or a rising edge. -/
  high : Bool
  deriving BEq

/-- What causes the storage cell to sample its data input. -/
inductive Trigger (n : Nat) where
  /-- Follow data continuously while the write enable is true. -/
  | latch
  /-- Sample on one clock edge, with optional asynchronous reset and reset bit. -/
  | edge (clock : Control n) (reset : Option (Control n × Bool))

/-- A scalar storage element. The data gate target is the Q output. -/
structure Cell (n : Nat) where
  /-- Driver metadata and D input expression. -/
  gate : Gate n
  /-- A false enable holds Q. Asynchronous reset takes precedence. -/
  enable : Formula n
  /-- Clock or level sensitivity. -/
  trigger : Trigger n
  /-- Binary power-up value, if specified by the elaborated subtype or declaration. -/
  initial : Option Bool

/-- An executable circuit cut at its state outputs. The last inputs to the
checked combinational network are Q values in the same order as the cells.
Only the preceding inputs are external ports. -/
structure Machine where
  /-- Combinational dependencies ordered with the state outputs available. -/
  logic : Checked
  /-- Each state output has one data equation and one control policy. -/
  cells : List (Cell logic.program.nets.size)

namespace Lowering

/-- One driver produced by the statement compiler. -/
inductive Driver (n : Nat) where
  /-- A gate that settles in dependency order. -/
  | gate (value : Gate n)
  /-- A state output with separate sample logic. -/
  | cell (value : Cell n)

/-- Recognize a single control wire, its inverse or comparison with a level. -/
private def control : Formula n → Option (Control n)
  | .read pin _ => some ⟨pin,true⟩
  | .not e => (control e).map fun c => {c with high := !c.high}
  | .binary op (.read pin _) (.constant v) | .binary op (.constant v) (.read pin _) =>
    if op == .eq then some ⟨pin,v⟩ else if op == .ne then some ⟨pin,!v⟩ else none
  | _ => none

/-- Recognize CLK'EVENT together with a test of the same signal's level. -/
private def eventEdge (ctx : Context n) (event level : Expr) : Result (Option (Control n)) := do
  let .attribute_ (.value signal) "event" [] := event.term | return none
  let [pin] ← ctx.select signal | fail "expected a scalar clock" event.origin
  let some test := control (← ctx.bit level) | fail "unsupported clock level test" level.origin
  if pin != test.pin then fail "event and clock level use different signals" level.origin
  return some test

/-- A clock expression must be a recognized primitive or an event test.
A user function that happens to have the same name is never a clock edge. -/
private def edge (ctx : Context n) (condition : Expr) : Result (Option (Control n)) := do
  let .call f args := condition.term | return none
  let .ok name := ctx.op f | return none
  match name, args with
  | "rising_edge", [clk] | "falling_edge", [clk] =>
    let [pin] ← ctx.select clk | fail "expected a scalar clock" clk.origin
    return some ⟨pin, name == "rising_edge"⟩
  | "and", [a,b] =>
    if let some clock ← eventEdge ctx a b then return some clock
    eventEdge ctx b a
  | _, _ => return none

/-- Gather the data path and any asynchronous reset path separately. -/
private structure Activation (n : Nat) where
  /-- Statements executed at an edge or during a combinational activation. -/
  code : List Behavior.Statement
  /-- None for level-sensitive logic. -/
  clock : Option (Control n) := none
  /-- Reset control and assignments in the reset arm. -/
  reset : Option (Control n × List Behavior.Statement) := none
  /-- True for a process starting with WAIT UNTIL. -/
  waits : Bool := false

/-- Split the standard edge, asynchronous reset and WAIT UNTIL templates. -/
private def activation (ctx : Context n) (code : List Behavior.Statement) :
    Result (Activation n) := do
  if let {node := .wait [] (some c) none, ..} :: rest := code then
    if let some clk ← edge ctx c then return {code := rest, clock := some clk, waits := true}
  let [{node := .branch c yes no, ..}] := code | return {code}
  if let some clk ← edge ctx c then
    unless no.isEmpty do fail "clock edge has a nonempty ELSE arm" c.origin
    return {code := yes, clock := some clk}
  if let [{node := .branch test data [], ..}] := no then
    if let some clk ← edge ctx test then
      let some reset := control (← ctx.bit c) | fail "expected one asynchronous reset signal" c.origin
      if reset.pin == clk.pin then fail "clock and reset must be distinct" c.origin
      return {code := data, clock := some clk, reset := some (reset,yes)}
  return {code}

/-- Check only the trigger signals of an edge process. A combinational
process or transparent latch must wake on data and enable changes. -/
private def checkSensitivity (ctx : Context n) (sensitivity : Behavior.Sensitivity)
    (act : Activation n) (writes : List (Write n)) (origin : Origin) : Result Unit := do
  if act.waits then return
  let .explicit signals := sensitivity
    | if sensitivity == .absent then fail "process must have a sensitivity list" origin else pure ()
  let pins ← signals.flatMapM ctx.select
  if let some clock := act.clock then
    unless pins.contains clock.pin && act.reset.all (fun r => pins.contains r.1.pin) do
      fail "missing clock or asynchronous reset in sensitivity list" origin
  else
    for w in writes do
      unless (w.data.dependencies ++ w.enable.dependencies).all pins.contains do
        fail "incomplete sensitivity list" origin

/-- Reset branches may specify an independent binary constant per target. -/
private def resetFor (rst : Option (Control n × Frame n)) (w : Write n) :
    Result (Option (Control n × Bool) × List Assignment) := do
  let some (pin, frame) := rst | return (none, [])
  let some entry := frame.writes.find? (·.target == w.target)
    | fail "asynchronous reset must cover every clocked target" w.output.origin
  let .constant value := entry.data | fail "asynchronous reset requires constant data" entry.output.origin
  unless entry.enable == .constant true do fail "conditional asynchronous reset" entry.output.origin
  return (some (pin,value), entry.assignments)

/-- A missing write on a clock edge is an enable. Without an edge it is
a latch. A complete level-sensitive assignment remains a gate. -/
private def driver (ctx : Context n) (index : Nat) (p : Concurrent.Process)
    (clock : Option (Control n)) (rst : Option (Control n × Frame n)) (w : Write n) :
    Result (Driver n) := do
  let (reset, sources) ← resetFor rst w
  let gate : Gate n := {
    process := ⟨index⟩, original := p, info := ← component ctx.checked p.owner
    target := w.target, output := w.output, expression := w.data
    assignments := sources ++ w.assignments }
  if clock.isNone && w.enable == .constant true then return .gate gate
  let trigger := match clock with
    | some clk => Trigger.edge clk reset
    | none => Trigger.latch
  let initial := initialBit ctx.checked ctx.nets[w.target.cast ctx.size.symm].source
  return .cell {gate, enable := w.enable, trigger, initial}

/-- Lower all the writes from one process using the instance that owns its code. -/
private def lowerBody (ctx : Context n) (index : Nat) (p : Concurrent.Process)
    (code : List Behavior.Statement) (origin : Origin) : Result (List (Driver n)) := do
  let act ← activation ctx code
  let run := statements ctx.checked.design.limits.maxDepth ctx {}
  let frame ← run act.code
  for w in frame.writes do checkSize [w.enable, w.data] w.output.origin
  for oid in ctx.checked.design.instances[p.owner.index]!.objects do
    let obj := ctx.checked.design.objects[oid.index]!
    if obj.class_ == .variable && (frame.locals.lookup obj.declaration).isNone then
      fail "stateful object requires a value on every activation" origin
  let rst ← act.reset.mapM fun (pin, xs) => do pure (pin, ← run xs)
  if rst.any (fun r => r.2.writes.length != frame.writes.length) then
    fail "asynchronous reset and clocked targets differ" origin
  checkSensitivity ctx p.sensitivity act frame.writes origin
  if frame.writes.isEmpty then fail "process must drive at least one signal" origin
  frame.writes.mapM (driver ctx index p act.clock rst)

/-- Translate explicit processes, concurrent statements and implicit port expressions. -/
def lowerProcess (ctx : Context n) (index : Nat) (p : Concurrent.Process) :
    Result (List (Driver n)) := do
  if p.postponed then fail "postponed process"
  match p.code with
  | .equivalent s guard =>
    if guard.isSome then fail "guarded assignment" s.origin
    lowerBody ctx index p [s] s.origin
  | .body scope =>
    let some body := ctx.checked.design.program.behavior.bodies.find? (·.scope == scope)
      | fail "missing process body"
    lowerBody ctx index p body.statements body.origin
  | .association _ target actual =>
    let caller := {ctx with owner := actual.owner}
    let frame ← writeBits ctx {} target (← caller.bits actual.expression) []
    frame.writes.mapM (driver ctx index p none none)

end Lowering
end LeanVHDL.CircuitIR.Netlist
