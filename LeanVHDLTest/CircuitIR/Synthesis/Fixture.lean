/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Evaluate

/-!
# Binary synthesis stimuli

The same inputs drive the embedded circuit, CircuitIR and both external
simulators. Combinational sweeps and clocked samples use VHDL port order.
-/

namespace LeanVHDLTest.Synthesis

open LeanVHDL ResolvedCore CircuitIR.Netlist VHDLFrontEnd

/-- A design paired with its external widths and chronological stimulus. -/
structure Fixture where
  /-- Name of the circuit under test. -/
  name : String
  /-- Embedded VHDL entity and architecture. -/
  source : CST.Tree
  /-- Number of bits in X. -/
  inputs : Nat
  /-- Number of bits in Y. -/
  outputs : Nat
  /-- Vectors in port order, one sample per nanosecond. -/
  vectors : List String

/-- Sweep the complete truth table, including sign changes and wraparound. -/
def sweep (width : Nat) : List String :=
  (List.range (2 ^ width)).map fun value =>
    String.ofList ((List.range width).reverse.map fun i => if value.testBit i then '1' else '0')

/-- Drive a clock transition only after the control and data inputs settle. -/
def clocks (controls : List String) : List String :=
  controls.flatMap fun x => ["0" ++ x, "1" ++ x, "0" ++ x]

end LeanVHDLTest.Synthesis
