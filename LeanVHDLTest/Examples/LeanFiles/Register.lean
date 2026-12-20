/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Rising-edge register

The register samples a two-bit input at 5 ns and 15 ns. The input changes
again at 7 ns, but the output holds through the falling edge at 10 ns.
Expand a rising edge to see the assignment take effect one delta later.
-/

namespace LeanVHDLTest.Examples.Register

set_option linter.style.emptyLine false in
/-- A two-bit register and its clock and data stimulus. -/
vhdl source where
  library ieee;
  use ieee.std_logic_1164.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal clk : std_logic := '0';
    signal d, q : std_logic_vector(1 downto 0) := "00";
  begin
    clk <= not clk after 5 ns;
    d <= "01" after 2 ns, "10" after 7 ns, "11" after 17 ns;
    process(clk) begin
      if rising_edge(clk) then
        q <= d;
      end if;
    end process;
  end architecture;
end vhdl

#trace_vhdl source (until := 20 ns)

end LeanVHDLTest.Examples.Register
