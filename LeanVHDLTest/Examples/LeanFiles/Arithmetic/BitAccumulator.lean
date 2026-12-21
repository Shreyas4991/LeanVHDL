/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A four-bit accumulator with a carry output

The accumulator adds the current sample on each rising edge. A fifth
bit retains the carry so the waveform shows the wrap from 13 to 2.
The IEEE bit context supplies the two-valued unsigned arithmetic.
-/

namespace LeanVHDLTest.Examples.BitAccumulator

/-- Add three samples and verify the sum and carry at each falling edge. -/
vhdl source where
  library ieee; context ieee.ieee_bit_context;

  entity bench is
  end entity;

  architecture sim of bench is
    signal clk, carry : bit := '0';
    signal sample, total : unsigned(3 downto 0) := "0000";
  begin
    clk <= '1' after 5 ns, '0' after 10 ns, '1' after 15 ns,
           '0' after 20 ns, '1' after 25 ns, '0' after 30 ns;
    sample <= "1101", "0101" after 10 ns, "0011" after 20 ns;

    process(clk)
      variable sum : unsigned(4 downto 0);
    begin
      if rising_edge(clk) then
        sum := resize(total, 5) + sample;
        total <= sum(3 downto 0);
        carry <= sum(4);
      end if;
    end process;

    process
    begin
      wait until falling_edge(clk);
      assert total = 13 and carry = '0' severity failure;
      wait until falling_edge(clk);
      assert total = 2 and carry = '1' severity failure;
      wait until falling_edge(clk);
      assert total = 5 and carry = '0' severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.BitAccumulator
