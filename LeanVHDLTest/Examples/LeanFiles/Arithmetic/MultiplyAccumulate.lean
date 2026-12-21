/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A signed multiply-accumulate circuit

Two four-bit inputs produce an eight-bit product. Each rising clock edge
adds the sign-extended product to a ten-bit accumulator. The three samples
give running totals of 18, −2 and −16. The reports show those totals in
decimal alongside the two's complement signals in the waveform.
-/

namespace LeanVHDLTest.Examples.MultiplyAccumulate

/-- Accumulate three products, changing both inputs on the falling edge. -/
vhdl source where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal clk : std_logic := '0';
    signal sample, weight : signed(3 downto 0);
    signal product : signed(7 downto 0);
    signal total : signed(9 downto 0) := (others => '0');
  begin
    sample <= to_signed(6, 4), to_signed(-5, 4) after 10 ns, to_signed(7, 4) after 20 ns;
    weight <= to_signed(3, 4), to_signed(4, 4) after 10 ns, to_signed(-2, 4) after 20 ns;
    product <= sample * weight;

    process (clk)
    begin
      if rising_edge(clk) then
        total <= total + resize(product, total'length);
      end if;
    end process;

    process
    begin
      for i in 1 to 3 loop
        wait for 5 ns;
        clk <= '1';
        wait for 5 ns;
        clk <= '0';
        report "Total = " & integer'image(to_integer(total));
      end loop;
      assert total = -16;
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.MultiplyAccumulate
