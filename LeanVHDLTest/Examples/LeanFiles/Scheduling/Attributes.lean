/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Events, activity and delayed copies

The assignment at 4 ns writes the current value again. It toggles the
transaction bit and restarts the quiet timer. The stable timer still expires
at 5 ns because the last change was at 2 ns. The copy follows each change
two nanoseconds later.
-/

namespace LeanVHDLTest.Examples.Scheduling.Attributes

set_option linter.style.emptyLine false in
/-- Observe four implicit signals through ordinary concurrent assignments. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal line, toggle, copy : bit;
    signal settled, idle : boolean := true;
  begin
    line <= '1' after 2 ns, '1' after 4 ns, '0' after 8 ns;
    toggle <= line'transaction;
    settled <= line'stable(3 ns);
    idle <= line'quiet(3 ns);
    copy <= line'delayed(2 ns);
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Scheduling.Attributes
