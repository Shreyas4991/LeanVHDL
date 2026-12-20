/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Transport delay preserves pulse widths

The input `pulse` goes high for 4, 5 and 6 ns. Each edge arrives at the
output `shifted` 5 ns later. Measure its first pulse from 6 ns to 10 ns.
-/

namespace LeanVHDLTest.Examples.Delay.Transport

set_option linter.style.emptyLine false in
/-- Delay three pulses without filtering them. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal pulse, shifted : bit;
  begin
    pulse <= '1' after 1 ns, '0' after 5 ns,
             '1' after 11 ns, '0' after 16 ns,
             '1' after 22 ns, '0' after 28 ns;
    shifted <= transport pulse after 5 ns;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Delay.Transport
