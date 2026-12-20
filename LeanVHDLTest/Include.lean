/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.VHDLFrontEnd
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
#include_vhdl "../examples/half_adder.vhd"

/-- A second inclusion can choose a different name for the same design. -/
#include_vhdl "../examples/half_adder.vhd" as dut

example : half_adder = dut := rfl

example : dut = (vhdl_file% "../examples/half_adder.vhd") := rfl

/-- Check the complete truth table using only the tree embedded by the command. -/
def run : IO Unit := do
  let files : List LeanVHDL.ResolvedCore.SourceFile := [{name := "half_adder.vhd", tree := dut}]
  let checked ← IO.ofExcept ((compileFiles files {entity := "half_adder"}).mapError reprStr)
  for (input, expected) in [("00", "00"), ("01", "10"), ("10", "10"), ("11", "01")] do
    let output ← IO.ofExcept (checked.program.evalBits input)
    unless output == expected do
      throw (IO.userError s!"half_adder({input}) produced {output}, expected {expected}")
  IO.println "Included VHDL half adder passed all four input vectors."

end LeanVHDLTest.Include
