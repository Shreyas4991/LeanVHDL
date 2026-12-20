/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Sampling before and after the last delta

Both observers wait for the first change of `clk`. The ordinary process reads
the previous value of data_out. The postponed process waits for the two
zero-delay assignments to settle. Both publish their observations 1 ns later.
Expand 2 ns to inspect the propagation through the two stages.
-/

namespace LeanVHDLTest.Examples.Scheduling.Postponed

set_option linter.style.emptyLine false in
/-- Compare ordinary and postponed sampling of a two-stage signal chain. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal clk, stage, data_out, early, settled : bit;
  begin
    clk <= '1' after 2 ns, '0' after 6 ns;
    stage <= clk;
    data_out <= stage;
    process begin
      wait on clk;
      early <= data_out after 1 ns;
      wait;
    end process;
    postponed process begin
      wait on clk;
      settled <= data_out after 1 ns;
      wait;
    end postponed process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Scheduling.Postponed
