/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.Examples.LeanFiles.SharedBus.Transceiver

/-!
# Two transceivers on one four-bit bus

Open either instance in the hierarchical diagram to inspect its data
and sample registers. The parent combines both contributions on each
line. The two instances share a single Verilog module definition.
-/

namespace LeanVHDLTest.Examples.SharedBus

/-- Each device has its own output enable and reads the same four lines. -/
vhdl pair where
  library ieee; use ieee.std_logic_1164.all;

  entity pair is
    port (
      clk, ea, eb : in std_logic;
      bus_level, qa, qb : out std_logic_vector(3 downto 0)
    );
  end entity;

  architecture rtl of pair is
    signal line : std_logic_vector(3 downto 0);
  begin
    left_side : entity work.transceiver
      port map (
        clk => clk,
        enable => ea,
        payload => "1010",
        pins => line,
        sampled => qa
      );
    right_side : entity work.transceiver
      port map (
        clk => clk,
        enable => eb,
        payload => "1100",
        pins => line,
        sampled => qb
      );
    bus_level <= line;
  end architecture;
end vhdl

#netlist_vhdl pair (imports := [transceiver])

#netlist_vhdl pair (imports := [transceiver]) (hierarchical := false)

#synth_vhdl pair (imports := [transceiver]) (hierarchical := true) (optimize := true)

end LeanVHDLTest.Examples.SharedBus
