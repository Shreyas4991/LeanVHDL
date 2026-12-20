/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Driver handoff without a signal event

At 2 ns the first driver releases the wire and the second takes over at
the same level. The observer sees activity on the wire, but its last
change still dates from 1 ns. At 3 ns the second driver releases the wire
and both indicators go high. The observer samples once per nanosecond.
-/

namespace LeanVHDLTest.Examples.Handoff

set_option linter.style.emptyLine false in
/-- Two drivers and a timed observer of the wire's activity and events. -/
vhdl source where
  library ieee;
  use ieee.std_logic_1164.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal wire : std_logic := 'Z';
    signal activity, changed : boolean := false;
  begin
    wire <= '0' after 1 ns, 'Z' after 2 ns;
    wire <= '0' after 2 ns, 'Z' after 3 ns;
    process begin
      wait for 1 ns;
      activity <= wire'active;
      changed <= wire'event;
    end process;
  end architecture;
end vhdl

#trace_vhdl source (until := 4 ns)

end LeanVHDLTest.Examples.Handoff
