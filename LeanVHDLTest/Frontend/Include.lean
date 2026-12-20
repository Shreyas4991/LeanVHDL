/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.HalfAdder
import LeanVHDL.CircuitIR.Netlist.Evaluate

/-!
# Including VHDL designs in Lean

The half adder exercises module-relative paths, default and explicit declaration
names, and the connection between file inclusion and combinational evaluation.
All file reads happen during Lean elaboration.
-/

namespace LeanVHDLTest.Include

open LeanVHDL.CircuitIR.Netlist

/-- The file stem becomes the Lean declaration name in this namespace. -/
#include_vhdl "../Examples/VHDLfiles/half_adder.vhdl"

/-- A second inclusion can choose a different name for the same design. -/
#include_vhdl "../Examples/VHDLfiles/half_adder.vhdl" as dut

example : half_adder = dut := rfl

example : dut = (vhdl_file% "../Examples/VHDLfiles/half_adder.vhdl") := rfl

/-- info: 01 -/
#guard_msgs in
#eval_vhdl dut "11" (top := "half_adder")

set_option linter.style.emptyLine false in
/-- Ambiguous tops must be selected by name, independently of declaration order. -/
private def checkSelection : IO Unit := do
  let source := [vhdl|
    entity first is
      port (x : in bit; y : out bit);
    end entity;

    architecture a of first is
    begin
      y <= x;
    end architecture;

    entity second is
      port (x : in bit; y : out bit);
    end entity;

    architecture a of second is
    begin
      y <= not x;
    end architecture;
  |]
  let .error _ := LeanVHDL.evaluate source "1"
    | throw (IO.userError "inferred a top despite multiple entities")
  let output ← IO.ofExcept (LeanVHDL.evaluate source "1" (top := "second"))
  unless output == "0" do throw (IO.userError "selected the wrong entity")
  for bits in ["0", "0X", "101"] do
    let .error _ := LeanVHDL.evaluate dut bits
      | throw (IO.userError s!"accepted invalid input {bits}")

/-- Check both the included and the Lean-authored design against the same truth table. -/
def run : IO Unit := do
  checkSelection
  let files : List LeanVHDL.ResolvedCore.SourceFile := [{name := "half_adder.vhdl", tree := dut}]
  let checked ← IO.ofExcept ((compileFiles files {entity := "half_adder"}).mapError reprStr)
  for (input, expected) in [("00", "00"), ("01", "10"), ("10", "10"), ("11", "01")] do
    let output ← IO.ofExcept (checked.program.evalBits input)
    let embedded ← IO.ofExcept (LeanVHDL.evaluate Examples.HalfAdder.source input)
    unless embedded == expected do
      throw (IO.userError s!"embedded half_adder({input}) produced {embedded}, expected {expected}")
    unless output == expected do
      throw (IO.userError s!"half_adder({input}) produced {output}, expected {expected}")
  IO.println "Included and embedded half adders passed all four input vectors."

end LeanVHDLTest.Include
