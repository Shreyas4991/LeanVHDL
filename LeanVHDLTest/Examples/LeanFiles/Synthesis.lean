/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDLTest.CircuitIR.Synthesis

/-!
# Inspecting generated Verilog in Infoview

Place the cursor on any `#synth_vhdl` line to see the module. Follow
the fixture name to its embedded VHDL source. The last two commands
show the same design with and without its entity boundaries.
-/

open LeanVHDLTest.Synthesis

-- A product and a quotient with computed operands, plus a barrel shifter.
#synth_vhdl cascade.source (optimize := true)

-- A fixed-point multiplier with two different rounding policies.
#synth_vhdl quantizer.source (optimize := true)

-- A combinational process with a function and an inout procedure.
#synth_vhdl processes.source

-- Two lanes with different generic values.
#synth_vhdl nested.source (top := "nested")

#synth_vhdl nested.source (top := "nested") (hierarchical := true) (optimize := true)
