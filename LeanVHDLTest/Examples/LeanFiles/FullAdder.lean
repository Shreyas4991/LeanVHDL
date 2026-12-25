/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.Examples.LeanFiles.HalfAdder

/-!
# A full adder built from two imported half adders

Open either child in the schematic and select a gate. Source navigation
opens the assignment in HalfAdder.lean. Both instances use that VHDL
definition with different port bindings.
-/

namespace LeanVHDLTest.Examples.FullAdder

/-- Add two bits and a carry input with two half adders and one OR. -/
vhdl source where
  library ieee; use ieee.std_logic_1164.all;

  entity full_adder is
    port (a, b, cin : in std_logic; sum, cout : out std_logic);
  end entity;

  architecture rtl of full_adder is
    signal partial_sum, first_carry, second_carry : std_logic;
  begin
    first : entity work.half_adder
      port map (
        a     => a,
        b     => b,
        sum   => partial_sum,
        carry => first_carry
      );

    second : entity work.half_adder
      port map (
        a     => partial_sum,
        b     => cin,
        sum   => sum,
        carry => second_carry
      );

    cout <= first_carry or second_carry;
  end architecture;
end vhdl

#synth_vhdl source (imports := [HalfAdder.source])

#netlist_vhdl source (imports := [HalfAdder.source])

#netlist_vhdl source (imports := [HalfAdder.source]) (hierarchical := false)

end LeanVHDLTest.Examples.FullAdder
