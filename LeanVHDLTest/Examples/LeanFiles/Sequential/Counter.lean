/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A counter with a persistent process variable

Each rising edge increments a two-bit count. The procedure updates its
variable argument before the process schedules the new output. Expand
35 ns to see the count wrap from three to zero and the carry rise.
Drag along `carry` from 35 ns to 45 ns to measure the 10 ns pulse.
-/

namespace LeanVHDLTest.Examples.Sequential.Counter

/-- Count rising edges modulo four and mark each wrap for one clock period. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal clk, carry : bit;
    signal count : integer range 0 to 3 := 0;
  begin
    clk <= not clk after 5 ns;
    process(clk)
      variable n : integer range 0 to 3 := 0;
      procedure increment(variable value : inout integer) is
      begin
        value := (value + 1) mod 4;
      end procedure;
    begin
      if rising_edge(clk) then
        increment(n);
        count <= n;
        if n = 0 then
          carry <= '1';
        else
          carry <= '0';
        end if;
      end if;
    end process;
  end architecture;
end vhdl

#trace_vhdl source (until := 50 ns)

end LeanVHDLTest.Examples.Sequential.Counter
