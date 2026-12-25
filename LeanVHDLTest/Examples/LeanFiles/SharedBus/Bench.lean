/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.SharedBus.Transceiver

/-!
# A shared bus with two clocked transceivers

The first transceiver drives 1010 at 5 ns. The second joins at 15 ns
with 1100, so the two middle lines disagree. Inspect both readback ports
at 20 ns to see 1XX0. The first device releases the bus at 25 ns and
the second at 35 ns. The final falling edge samples four floating lines.
-/

namespace LeanVHDLTest.Examples.SharedBus

/-- Drive two instances of the imported entity from the same clock. -/
vhdl bench where
  library ieee;
  use ieee.std_logic_1164.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal clk : std_logic := '0';
    signal enable_a : std_logic := '1';
    signal enable_b : std_logic := '0';
    signal lines : std_logic_vector(3 downto 0) := "ZZZZ";
    signal read_a, read_b : std_logic_vector(3 downto 0);
  begin
    clk <= not clk after 5 ns;
    enable_a <= '0' after 22 ns;
    enable_b <= '1' after 12 ns, '0' after 32 ns;

    device_a : entity work.transceiver
      port map (
        clk     => clk,
        enable  => enable_a,
        payload => "1010",
        pins    => lines,
        sampled => read_a
      );

    device_b : entity work.transceiver
      port map (
        clk     => clk,
        enable  => enable_b,
        payload => "1100",
        pins    => lines,
        sampled => read_b
      );
  end architecture;
end vhdl

#trace_vhdl bench (imports := [transceiver]) (until := 40 ns)

end LeanVHDLTest.Examples.SharedBus
