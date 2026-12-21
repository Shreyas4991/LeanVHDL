/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Four words of local memory

The first two rising edges store words at addresses 1 and 2. A read
on the third edge retrieves the first word. The process variable keeps
its contents across activations. On a write, the output sees the new
word immediately because the variable assignment precedes the read.
-/

namespace LeanVHDLTest.Examples.Arrays.Scratchpad

/-- Write two locations, then read the first location back. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    type memory is array (0 to 3) of bit_vector(3 downto 0);
    signal clk, we : bit;
    signal address : integer range 0 to 3;
    signal data_in, data_out : bit_vector(3 downto 0);
  begin
    clk <= '1' after 5 ns, '0' after 10 ns, '1' after 15 ns,
           '0' after 20 ns, '1' after 25 ns, '0' after 30 ns;
    we <= '1', '0' after 20 ns;
    address <= 1, 2 after 10 ns, 1 after 20 ns;
    data_in <= "1010", "0101" after 10 ns, "0000" after 20 ns;

    process(clk)
      variable words : memory;
    begin
      if rising_edge(clk) then
        if we = '1' then
          words(address) := data_in;
        end if;
        data_out <= words(address);
      end if;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Arrays.Scratchpad
