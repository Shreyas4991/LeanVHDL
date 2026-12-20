/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL

/-!
# A free-running clock and a zero-delay copy

The clock toggles every 5 ns. Its copy follows one delta cycle later at the
same physical time. The first waveform shows the settled values over 20 ns.
The second expands the first edge in picoseconds to show when the copy
catches up. Change the unit in the Infoview to compare the two timelines.
-/

namespace LeanVHDLTest.Examples.Clock

/-- A 10 ns clock driving a concurrent signal assignment. -/
vhdl source where
  entity bench is end;
  architecture sim of bench is
    signal clk, mirror : bit := '0';
  begin
    clk <= not clk after 5 ns;
    mirror <= clk;
  end architecture;
end vhdl

#trace_vhdl source (until := 20 ns)

#trace_vhdl source (until := 5 ns) (deltas := true) (unit := ps)

end LeanVHDLTest.Examples.Clock
