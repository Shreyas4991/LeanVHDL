/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Liveness

/-!
# Comparing optimized circuits with unknown inputs

Each check holds the external inputs and storage outputs fixed and evaluates
the original and optimized equations in dependency order. A retained wire,
storage input or enable must agree even when some of those bits are unknown.
This exercises the export pass independently of a Verilog simulator.
-/

namespace LeanVHDLTest.Synthesis

open LeanVHDL.CircuitIR.Netlist

/-- Exhaust ternary assignments through four bits. For larger designs,
sample a deterministic set of patterns across all bit positions. -/
private def stimulus (width pattern lane : Nat) : Formula.Bit :=
  let digit := if width ≤ 4 then pattern / 3 ^ lane else (hash (pattern,lane)).toNat
  match digit % 3 with
  | 0 => none
  | 1 => some false
  | _ => some true

/-- Drive each input and Q pin independently. All other wires start unknown,
so a missing driver cannot inherit the original circuit's value. -/
private def initial (p : Program) (pattern : Nat) : Array Formula.Bit := Id.run do
  let mut pins := Array.replicate p.nets.size none
  for input in p.inputs, lane in [:p.inputs.size] do
    pins := pins.set! input.net.val (stimulus p.inputs.size pattern lane)
  return pins

/-- Evaluate one schedule with only its own surviving literal connections. -/
private def evaluateSchedule (gates : List (Gate n)) (seeds : List (Fin n × Bool))
    (pins : Array Formula.Bit) : Array Formula.Bit :=
  let start := seeds.foldl (fun acc item => acc.set! item.1.val (some item.2)) pins
  gates.foldl Optimization.step start

/-- Check the data and enable separately, including the data of closed latches. -/
private def checkCells (pairs : List (Cell n × Cell n)) (a b : Array Formula.Bit)
    (context : String) : IO Unit := do
  for (old,new) in pairs do
    unless Formula.sample a old.gate.expression == Formula.sample b new.gate.expression &&
        Formula.sample a old.enable == Formula.sample b new.enable do
      throw (IO.userError s!"{context} changed storage input {old.gate.target.val}")

/-- Restore global dependency order after local partitioning. Compare all
surviving drivers and ports, including otherwise unobserved protected taps. -/
private def checkLayout (m : Machine) (keep : Preservation) (flat : Bool) : IO Unit := do
  let some parts := (Hierarchy.parts m [] keep.scopes flat).toOption
    | throw (IO.userError "cannot partition circuit for partial samples")
  let p := m.logic.program
  let result := (Optimization.run m keep.pins parts).1
  let gates := result.flatMap (·.gates)
  let ordered := p.gates.filterMap fun g => gates.find? (·.target == g.target)
  let ports := result.flatMap fun r => r.ports.flatMap (·.pins)
  let observed := ports ++ ordered.map (·.target)
  let seeds := result.flatMap (·.seeds)
  let cells := result.flatMap (·.cells)
  let pairs := m.cells.filterMap fun c =>
    (cells.find? (·.gate.target == c.gate.target)).map (c,·)
  unless ordered.length == gates.length && pairs.length == m.cells.length &&
      cells.length == m.cells.length do throw (IO.userError "unexpected driver or storage identity")
  let count := if p.inputs.size ≤ 4 then 3 ^ p.inputs.size else 81
  for i in [:count] do
    let start := initial p i
    let a := evaluateSchedule p.gates p.seeds start
    let b := evaluateSchedule ordered seeds start
    let context := s!"{p.info.entity} flat={flat} ternary pattern {i}"
    for pin in observed do
      unless a[pin.val]? == b[pin.val]? do throw (IO.userError s!"{context} changed net {pin.val}")
    checkCells pairs a b context

/-- Compare both retained and flattened layouts under the source constraints. -/
def checkPartialSamples (m : Machine) : IO Unit := do
  let some keep := (Preservation.resolve m [] true).toOption
    | throw (IO.userError "cannot resolve preservation attributes for partial samples")
  for flat in [false,true] do checkLayout m keep flat

end LeanVHDLTest.Synthesis
