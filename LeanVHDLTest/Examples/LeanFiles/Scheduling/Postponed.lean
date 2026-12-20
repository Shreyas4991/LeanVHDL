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

set_option linter.style.emptyLine false in
/-- The clock edge resumes the wait at 2 ns. The observer executes after the
stage changes in the following delta, when the edge predicate is false again.
This is the minimal postponed wait reproducer for VHDL-2008 §10.2, note 2. -/
vhdl edge where
  entity bench is
  end entity;

  architecture sim of bench is
    signal clk, stage, captured : bit;
    signal edge_now : boolean := true;
  begin
    clk <= '1' after 2 ns;
    stage <= clk;
    postponed process begin
      wait until rising_edge(clk);
      captured <= stage after 1 ns;
      edge_now <= clk'event after 1 ns;
      wait;
    end postponed process;
  end architecture;
end vhdl

#trace_vhdl edge (deltas := true)

end LeanVHDLTest.Examples.Scheduling.Postponed
