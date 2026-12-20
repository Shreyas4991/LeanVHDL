/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A free-running clock and a zero-delay copy

The clock toggles every 5 ns. Its copy follows one delta cycle later at the
same physical time. The first waveform covers 1 µs. Place cursor A at 5 ns
and cursor B at 15 ns to measure a 10 ns period. Expand the first edge to
inspect the propagation delta, or use the second view in picoseconds.
-/

namespace LeanVHDLTest.Examples.Clock

set_option linter.style.emptyLine false in
/-- A 10 ns clock driving a concurrent signal assignment. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal clk, mirror : bit := '0';
  begin
    clk <= not clk after 5 ns;
    mirror <= clk;
  end architecture;
end vhdl

#trace_vhdl source (until := 1 us)

#trace_vhdl source (until := 5 ns) (deltas := true) (unit := ps)

end LeanVHDLTest.Examples.Clock
