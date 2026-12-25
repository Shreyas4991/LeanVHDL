/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.AsyncFIFO.Chain

/-!
# Stopping and restarting the clock between two FIFOs

The source fills the first queue while the link clock is stopped.
Watch full, pending and dout. After the clock restarts, the first
byte moves into the bridge at 63 ns and reaches the sink at 95 ns.
-/

namespace LeanVHDLTest.Examples.AsyncFIFO

/-- Hold a fifth byte at the input until the first queue has room. -/
vhdl pause where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal source_clk : bit;
    --! Testbench clock held low for the first 48 ns.
    signal link_clk : bit;
    signal sink_clk : bit;
    signal reset : bit := '1';
    signal push, full, empty, pending, fetch, send : boolean;
    signal din, dout : unsigned(7 downto 0);
  begin
    dut : entity work.fifo_chain
      port map (
        source_clk => source_clk,
        link_clk   => link_clk,
        sink_clk   => sink_clk,
        reset      => reset,
        push       => push,
        pop        => true,
        din        => din,
        dout       => dout,
        full       => full,
        empty      => empty,
        pending    => pending,
        fetch      => fetch,
        send       => send
      );

    source_clk <= not source_clk after 2 ns when now < 160 ns else '0';
    sink_clk <= not sink_clk after 5 ns when now < 160 ns else '0';
    process
    begin
      wait for 48 ns;
      for cycle in 1 to 18 loop
        wait for 3 ns;
        link_clk <= '1';
        wait for 3 ns;
        link_clk <= '0';
      end loop;
      wait;
    end process;

    reset <= '0' after 1 ns;
    push <= true, false after 76 ns;
    din <= x"11", x"22" after 4 ns, x"33" after 8 ns, x"44" after 12 ns, x"55" after 16 ns;

    process
    begin
      wait for 47 ns;
      assert full and empty and not pending report "link failed to stop" severity failure;
      wait for 17 ns;
      assert pending and full and empty report "bridge missed first byte" severity failure;
      wait for 30 ns;
      assert dout = x"00" and not empty report "early read" severity failure;
      for i in 1 to 5 loop
        wait until rising_edge(sink_clk);
        assert not empty report "missing byte" severity failure;
        wait for 1 ns;
        assert dout = to_unsigned(17 * i, 8) report "wrong byte" severity failure;
      end loop;
      assert empty and not full and not pending report "queues failed to drain" severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl pause (imports := [design, chain])

end LeanVHDLTest.Examples.AsyncFIFO
