/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Comparing transport and default inertial delay

Both assignments read the same input, `pulse`. The output named `shifted`
copies every edge 5 ns later. The output named `filtered` uses VHDL's
default inertial delay, so the 4 ns pulse disappears. The 5 ns pulse survives
because its leading edge arrives at 16 ns before the falling input edge is
processed. The final 6 ns pulse passes through both paths.
-/

namespace LeanVHDLTest.Examples.Delay.Inertial

set_option linter.style.emptyLine false in
/-- Drive both delay mechanisms with the same three pulses. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal pulse, shifted, filtered : bit;
  begin
    pulse <= '1' after 1 ns, '0' after 5 ns,
             '1' after 11 ns, '0' after 16 ns,
             '1' after 22 ns, '0' after 28 ns;
    shifted <= transport pulse after 5 ns;
    filtered <= pulse after 5 ns;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Delay.Inertial
