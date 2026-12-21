/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Ending a clocked testbench with STD.ENV.FINISH

The clock would run forever on its own. The checker counts three rising
edges and waits one delta at each edge for the output to update. At 25 ns
it finishes with explicit status zero. The waveform ends before the next
falling edge, with the final count and the checker's report still visible.
-/

namespace LeanVHDLTest.Examples.Verification.Finish

set_option linter.style.emptyLine false in
/-- Check each count after its scheduled update, then finish the run. -/
vhdl source where
  use std.env.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal clk : bit;
    signal count : integer := 0;
  begin
    clk <= not clk after 5 ns;

    counter : process(clk)
    begin
      if rising_edge(clk) then
        count <= count + 1;
      end if;
    end process;

    checker : process
    begin
      for expected in 1 to 3 loop
        wait until rising_edge(clk);
        wait for 0 ns;
        assert count = expected report "Unexpected count" severity failure;
      end loop;
      report "Checked " & integer'image(count) & " rising edges";
      finish(status => 0);
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Verification.Finish
