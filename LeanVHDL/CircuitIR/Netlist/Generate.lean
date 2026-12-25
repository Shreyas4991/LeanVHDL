/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Storage

/-!
# Extracting combinational and sequential circuits

The compiler resolves port aliases, lowers each process into scalar drivers
and orders the logic between state elements. Each storage output is a distinct
input to the checked combinational network. Register feedback crosses a clock
edge, whereas a loop through transparent latches requires a timing model and
is rejected. The settled evaluator accepts only the stateless subset.
-/

namespace LeanVHDL.CircuitIR.Netlist

open ResolvedCore Lowering

/-- Order only the combinational gates. Multiple outputs from one process
can occupy different positions in the schedule. -/
private def schedule (available : List (Fin n)) (work : List (Gate n)) :
    Result (List (Gate n)) := do
  let mut ready := available
  let mut pending := work
  let mut gates := []
  for _ in [:work.length] do
    let some next := pending.find? (fun g => g.expression.dependencies.all ready.contains)
      | fail "cycle, undriven signal or state dependency" (pending.head?.map (·.output.origin) |>.getD {})
    pending := pending.filter (·.target != next.target)
    ready := next.target :: ready
    gates := next :: gates
  return gates.reverse

/-- A latch with a direct external enable is closed in one phase. A closed
latch provides its stored value independently of the current data input. -/
private structure Path (n : Nat) where
  /-- Signal whose settled value is requested. -/
  pin : Fin n
  /-- Values required when the path is transparent. -/
  deps : List (Fin n)
  /-- A direct external enable, when present. -/
  phase : Option (Control n) := none

/-- Only split on an input that actually breaks a residual cycle. Every
phase must be acyclic. Limit branching on unrelated external controls. -/
private def transparentSafe : Nat → List (Fin n) → List (Path n) → Bool
  | 0, _, _ => false
  | fuel+1, inputs, paths => Id.run do
    let mut ready := inputs
    let mut pending := paths
    for _ in [:paths.length] do
      let some next := pending.find? (fun p => p.deps.all ready.contains) | break
      pending := pending.filter (·.pin != next.pin)
      ready := next.pin :: ready
    if pending.isEmpty then return true
    let controls := pending.filterMap (·.phase)
    let some c := controls.find? (fun x => controls.contains {x with high := !x.high})
      | return false
    for level in [false,true] do
      let (closed,other) := pending.partition fun p =>
        p.phase == some {c with high := level}
      unless transparentSafe fuel (closed.map (·.pin) ++ ready) other do return false
    return true

/-- Require external clocks and validate all instantaneous dependencies. -/
private def checkCells (inputs : List (Fin n)) (constants : List (Fin n))
    (gates : List (Gate n)) (cells : List (Cell n)) : Result Unit := do
  let mut ready := inputs ++ constants
  let mut pending : List (Path n) := gates.map fun g => {pin := g.target, deps := g.expression.dependencies}
  for cell in cells do
    match cell.trigger with
    | .edge clock reset =>
      unless inputs.contains clock.pin && reset.all (fun r => inputs.contains r.1.pin) do
        fail "clock and asynchronous reset must be top-level input nets" cell.gate.output.origin
      ready := cell.gate.target :: ready
    | .latch =>
      let phase := (control cell.enable).filter (fun c => inputs.contains c.pin)
      let deps := cell.gate.expression.dependencies ++ cell.enable.dependencies
      pending := {pin := cell.gate.target, deps, phase} :: pending
  unless transparentSafe 12 ready pending do
    fail "transparent latch feedback or undriven latch input requires a timing model"
  ready := pending.map (·.pin) ++ ready
  for cell in cells do
    unless (cell.gate.expression.dependencies ++ cell.enable.dependencies).all ready.contains do
      fail "undriven storage input" cell.gate.output.origin

/-- Package the existing routing and evaluation proofs without introducing
a dummy driver for feedback. -/
private def certify (p : Program) (cells : List (Cell p.nets.size)) : Result Machine := do
  if valid : validate p = true then
    if links : p.LinksSound then
      if ordered : FutureSafe p.gates then
        if inputs : p.InputLookup then
          if readOnly : p.InputsReadOnly then
            return ⟨⟨p, valid, links, ordered, inputs, readOnly⟩, cells⟩
          else fail "input is driven by a process"
        else fail "ambiguous input aliases"
      else fail "internal topological-order check failed"
    else fail "internal port-connection check failed"
  else fail "undriven output or invalid dataflow schedule"

/-- Separate the external interface from the state pins appended in cell order. -/
private def assemble (encoding : StateEncoding) (checked : Semantic.Concurrent.CheckedDesign) (nets : Array Net)
    (gates : List (Gate nets.size)) (cells : List (Cell nets.size)) : Result Machine := do
  let (external, outputs) ← boundary checked nets
  let ports := external.toList.map (·.net)
  let targets := gates.map (·.target) ++ cells.map (·.gate.target)
  if targets.eraseDups.length != targets.length then fail "multiple drivers need a resolution model"
  if ports.any targets.contains then fail "internally driven input port"
  let mut seeds := []
  for pin in List.finRange nets.size do
    if ports.contains pin || targets.contains pin then continue
    let src := nets[pin].source
    if checked.design.objects[src.leaf.object.index]!.class_ == .variable then continue
    if let some bit := initialBit checked src encoding then seeds := (pin,bit) :: seeds
  let inputs := external ++ cells.toArray.map fun c =>
    ({net := c.gate.target, info := c.gate.output} : Binding nets.size)
  let constants := seeds.map Prod.fst
  let ordered ← schedule (inputs.toList.map (·.net) ++ constants) gates
  if !cells.isEmpty then checkCells ports constants ordered cells
  let info := (← Source.capture checked checked.design.root).info
  certify {source := checked, info, nets, inputs, outputs, seeds := seeds.reverse, gates := ordered} cells

/-- In a settled circuit, an input conversion is combinational logic in
the caller. Reuse association lowering and recheck the resulting drivers.
Simulation keeps the original connections for delta-cycle propagation. -/
private def lowerInputConversions (checked : Semantic.Concurrent.CheckedDesign) :
    Result Semantic.Concurrent.CheckedDesign := do
  let design := checked.design
  if design.converted.isEmpty then return checked
  let mut processes := design.processes
  for port in design.converted do
    if port.conversion.outward.isSome then
      fail "output port conversions require separate logic" port.formalName.origin
    let some expression := port.conversion.inward
      | fail "missing input conversion" port.actualName.origin
    let owner := design.objects[port.formal.index]!.owner
    let sensitivity := Semantic.Concurrent.associationSensitivity design.program.behavior.library expression
    processes := processes.push {
      owner, sensitivity, postponed := false
      code := .association port.formal port.formalName {owner := port.caller, expression} }
  let lowered := {design with processes, converted := #[]}
  Semantic.Concurrent.checkDesign {lowered with drivers := ← Semantic.Concurrent.discoverDrivers lowered}

/-- Extract a checked state transition system, including designs without storage. -/
def generateMachine (checked : Semantic.Concurrent.CheckedDesign)
    (encoding := StateEncoding.binary) : Result Machine := do
  let checked ← lowerInputConversions checked
  let design := checked.design
  for node in design.instances do
    if let .unbound .. := node.kind then fail "unbound component"
  for obj in design.objects do
    if obj.class_ == .variable && (design.instances[obj.owner.index]!.kind matches .process_) then
      continue
    if ![.signal, .constant, .generic_, .loopParameter].contains obj.class_ then
      fail "stateful object requires separate RTL lowering"
  let nets ← catalog checked encoding
  let mut gates := []
  let mut cells := []
  for process in design.processes, index in [:design.processes.size] do
    let ctx := {checked, nets, encoding, size := rfl, owner := process.owner : Context nets.size}
    for driver in ← lowerProcess ctx index process do
      match driver with
      | .gate g => gates := g :: gates
      | .cell c => cells := c :: cells
  assemble encoding checked nets gates.reverse cells.reverse

/-- Extract a stateless circuit for the original combinational API. -/
def generate (checked : Semantic.Concurrent.CheckedDesign) : Result Checked := do
  let machine ← generateMachine checked
  if let some cell := machine.cells.head? then
    fail "process must drive a combinational value on every path" cell.gate.output.origin
  return machine.logic

/-- Elaborate VHDL inputs and require a stateless checked circuit. -/
def compileFiles (files : List SourceFile) (top : Semantic.Concurrent.Top)
    (limits : Semantic.Concurrent.Limits := {}) : Result Checked := do
  generate (← Semantic.Concurrent.elaborateFiles files top limits)

end LeanVHDL.CircuitIR.Netlist
