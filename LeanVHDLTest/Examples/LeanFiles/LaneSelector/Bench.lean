/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.LaneSelector.Selector

/-!
# Two lanes with opposite port directions

Lane 3 connects to input 0 and lane 2 to input 1 by position. At 5 ns
the address selects the second lane. Its payload arrives at 6 ns, but
it becomes valid only at 9 ns. The first lane changes while unselected
and the new payload appears at the output at 16 ns.
-/

namespace LeanVHDLTest.Examples.LaneSelector

/-- Switch between two packets and update a single field while selected. -/
vhdl bench where
  use work.lane_types.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal inputs : lanes(3 downto 2) := (('1', "1010"), ('0', "0101"));
    signal address : integer range 0 to 1;
    signal result : packet;
  begin
    mux : entity work.selector
      port map (
        inputs   => inputs,
        address  => address,
        selected => result
      );

    address <= 1 after 5 ns, 0 after 15 ns;
    inputs(2).valid <= '1' after 8 ns;
    inputs(3) <= ('1', "1100") after 12 ns;
  end architecture;
end vhdl

#trace_vhdl bench (imports := [selector])

end LeanVHDLTest.Examples.LaneSelector
