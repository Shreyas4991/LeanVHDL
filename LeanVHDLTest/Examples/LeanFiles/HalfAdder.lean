/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Evaluating and synthesizing an embedded half adder

This example embeds a two-input circuit in Lean and computes its sum and carry.
The first output bit is the sum. The second is the carry. The synthesis
command displays the corresponding two-gate Verilog module in Infoview.
-/

namespace LeanVHDLTest.Examples.HalfAdder

/-- A combinational half adder expressed directly in VHDL-2008. -/
vhdl source where
  library ieee;
  use ieee.std_logic_1164.all;

  entity half_adder is
    port (a, b : in std_logic; sum, carry : out std_logic);
  end entity;

  architecture rtl of half_adder is
  begin
    sum <= a xor b;
    carry <= a and b;
  end architecture;
end vhdl

#eval_vhdl source "11"

#synth_vhdl source

#netlist_vhdl source

end LeanVHDLTest.Examples.HalfAdder
