/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Evaluate

/-!
# Executing an extracted circuit on stable input samples

A sample updates transparent latches and asynchronous resets, then samples
all active clock edges from the same settled signals. The new state settles
again before outputs are observed. The first input establishes the clock
levels. This is a functional model for binary input vectors with setup and
hold respected. It has no propagation delays or analog timing model.
-/

namespace LeanVHDL.CircuitIR.Netlist.Machine

open ResolvedCore

open Formula (Bit)

/-- The equation evaluator used for data paths and storage enables alike. -/
private abbrev Reader (m : Machine) := Array Bit → Formula m.logic.program.nets.size → Bit

/-- Count only physical inputs. The remaining pins carry storage outputs. -/
def inputCount (m : Machine) : Nat := m.logic.program.inputs.size - m.cells.length

/-- Evaluate the acyclic network with externally driven and stored bits fixed. -/
private def propagate (m : Machine) (read : Reader m) (pins : Array Bit) : Array Bit := Id.run do
  let mut result := pins
  for g in m.logic.program.gates do
    let value := read result g.expression
    result := result.set! g.target.val value
  return result

/-- Apply an enable, preserving the old output while closed. -/
private def sample (m : Machine) (read : Reader m) (pins : Array Bit)
    (cell : Cell m.logic.program.nets.size) : Bit :=
  match read pins cell.enable with
  | some true => read pins cell.gate.expression
  | some false => pins[cell.gate.target.val]?.join
  | none => none

/-- Transparent paths are acyclic. Each pass propagates through at least
one additional latch. Reset never waits for a clock edge. -/
private def settle (m : Machine) (read : Reader m) (start : Array Bit) : Array Bit := Id.run do
  let mut pins := propagate m read start
  for _ in [:m.cells.length] do
    let mut next := pins
    for cell in m.cells do
      let i := cell.gate.target.val
      match cell.trigger with
      | .latch => next := next.set! i (sample m read pins cell)
      | .edge _ reset =>
        if let some (pin,value) := reset then
          if pins[pin.pin.val]! == some pin.high then next := next.set! i (some value)
    if pins == next then break
    pins := propagate m read next
  return pins

/-- Read all flip-flop inputs before publishing any clocked update. -/
private def clock (m : Machine) (read : Reader m) (old pins : Array Bit) : Array Bit := Id.run do
  let mut next := pins
  for cell in m.cells do
    let .edge clk reset := cell.trigger | continue
    if reset.any (fun r => pins[r.1.pin.val]! == some r.1.high) then continue
    if old[clk.pin.val]! == some (!clk.high) && pins[clk.pin.val]! == some clk.high then
      next := next.set! cell.gate.target.val (sample m read pins cell)
  return settle m read next

/-- Execute all samples using the same evaluator on every settling pass. -/
private def runUsing (m : Machine) (read : Reader m) (inputs : List String) : Except String (List String) := do
  let p := m.logic.program
  let mut pins : Array Bit := Array.replicate p.nets.size none
  for (i,value) in p.seeds do pins := pins.set! i.val (some value)
  for cell in m.cells do pins := pins.set! cell.gate.target.val cell.initial
  let mut outputs := #[]
  for input in inputs do
    let old := pins
    if input.length != m.inputCount then throw s!"expected {m.inputCount} input bits"
    for port in p.inputs, bit in input.toList do
      unless bit == '0' || bit == '1' do throw "expected a binary input vector"
      pins := pins.set! port.net.val (some (bit == '1'))
    pins := clock m read old (settle m read pins)
    let values := p.outputs.toList.map fun port =>
      match pins[port.net.val]! with
      | none => 'X'
      | some v => if v then '1' else '0'
    outputs := outputs.push (String.ofList values)
  return outputs.toList

/-- Apply a sequence of binary input vectors in flattened VHDL input order.
Return one settled output vector per sample. X denotes an unknown initial
state or a result that still depends on it. Change data and clocks in
separate samples when testing synchronous logic. -/
def runBits (m : Machine) (inputs : List String) : Except String (List String) :=
  runUsing m Formula.sample inputs

/-- Run with the same equation rewrites as optimized Verilog export. -/
def runOptimized (m : Machine) (inputs : List String) : Except String (List String) :=
  runUsing m (fun pins e => Formula.sample pins e.simplify) inputs

/-- Constant folding preserves the whole trace, including unknown initial
bits, simultaneous clock edges, transparent settling and malformed inputs.
The statement quantifies over arbitrary machines and finite input histories. -/
theorem runOptimized_eq (m : Machine) (inputs : List String) :
    m.runOptimized inputs = m.runBits inputs := by
  have same : (fun pins e => Formula.sample pins e.simplify : Reader m) = Formula.sample := by
    funext pins e
    exact Formula.sample_simplify pins e
  unfold runOptimized runBits
  rw [same]

/-- Elaborate the selected top once for both circuit execution and export. -/
def elaborate (files : List SourceFile) (top : Semantic.Concurrent.Top)
    (genericMap : Option String := none) : Except String Semantic.Concurrent.CheckedDesign := do
  let mapping := genericMap.map fun actuals =>
    {entity := top.entity, library := top.library, actuals : Units.RootMap}
  let format := SourceFile.formatDiagnostics files top.entity
  let index ← (indexFiles files mapping).mapError format
  (Semantic.Concurrent.elaborateIndex index top).mapError format

/-- Compile a machine that satisfies the Boolean single-driver invariants. -/
def compile (files : List SourceFile) (top : Semantic.Concurrent.Top)
    (genericMap : Option String := none) (encoding := StateEncoding.binary) : Except String Machine := do
  let design ← elaborate files top genericMap
  (generateMachine design encoding).mapError (SourceFile.formatDiagnostics files top.entity)

end LeanVHDL.CircuitIR.Netlist.Machine
