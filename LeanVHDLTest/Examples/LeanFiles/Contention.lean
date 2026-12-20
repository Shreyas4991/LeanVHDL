/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Two drivers sharing a wire

The drivers disagree from 4 ns to 6 ns, so the wire reads X. Releasing
the first driver leaves a single high level. When both release the wire
at 8 ns its value returns to high impedance (Z).
-/

namespace LeanVHDLTest.Examples.Contention

set_option linter.style.emptyLine false in
/-- Two independent drivers and the resolved signal they drive. -/
vhdl source where
  library ieee;
  use ieee.std_logic_1164.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a, b, wire : std_logic := 'Z';
  begin
    a <= '0' after 2 ns, 'Z' after 6 ns;
    b <= '1' after 4 ns, 'Z' after 8 ns;
    wire <= a;
    wire <= b;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Contention
