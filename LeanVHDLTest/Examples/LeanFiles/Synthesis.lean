/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL.Widgets.Netlist
import LeanVHDLTest.CircuitIR.Synthesis

/-!
# Inspecting generated Verilog in Infoview

Place the cursor on any `#synth_vhdl` line to see the module. Follow
the fixture name to its embedded VHDL source. Compare the three exports
of `nested` to see how individual entity boundaries affect the same circuit.
-/

open LeanVHDLTest.Synthesis

-- Compare the original mux with the single shared AND gate. The marked
-- signal and the unused labeled assignment each retain their own AND.
#synth_vhdl sharing.source (top := "sharing_demo")

#synth_vhdl sharing.source (top := "sharing_demo") (optimize := true)

#netlist_vhdl sharing.source (top := "sharing_demo")

-- A product and a quotient with computed operands, plus a barrel shifter.
#synth_vhdl cascade.source (optimize := true)

-- A fixed-point multiplier with two different rounding policies.
#synth_vhdl quantizer.source (optimize := true)

-- A combinational process with a function and an inout procedure.
#synth_vhdl processes.source

-- Two lanes with different generic values.
#synth_vhdl nested.source (top := "nested")

#synth_vhdl nested.source (top := "nested") (hierarchical := true) (optimize := true)

-- Inline the first lane and only the stage inside the second lane.
#synth_vhdl nested.source (top := "nested") (flatten := ["first", "second.u"]) (optimize := true)

-- Two instances share one capture definition. Each owns its registers.
#synth_vhdl registerPair.source (top := "register_pair") (hierarchical := true)

#netlist_vhdl registerPair.source (top := "register_pair") (optimize := true)

-- Keep two generated instances and inline the middle one.
#synth_vhdl tiles.source (top := "tiles") (flatten := ["lanes(1).u"])
