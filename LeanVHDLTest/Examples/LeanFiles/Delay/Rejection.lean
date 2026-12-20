/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A rejection limit shorter than the propagation delay

The paths have a 10 ns propagation delay. At 16 ns the leading edge of
the 5 ns pulse is still pending for 21 ns. It lies exactly at the rejection
cutoff and is cancelled. Only the 6 ns pulse survives on filtered.
-/

namespace LeanVHDLTest.Examples.Delay.Rejection

set_option linter.style.emptyLine false in
/-- Compare an explicit 5 ns rejection limit with a transport reference. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal pulse, shifted, filtered : bit;
  begin
    pulse <= '1' after 1 ns, '0' after 5 ns,
             '1' after 11 ns, '0' after 16 ns,
             '1' after 22 ns, '0' after 28 ns;
    shifted <= transport pulse after 10 ns;
    filtered <= reject 5 ns inertial pulse after 10 ns;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Delay.Rejection
