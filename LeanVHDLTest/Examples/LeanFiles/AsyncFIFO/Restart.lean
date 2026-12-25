/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.AsyncFIFO.Design

/-!
# Resetting a full FIFO between clock edges

The queue fills at 14 ns. Reset at 16 ns discards the four pending words
before the next read. Watch the synchronized write pointer reach the reader
at 33 ns. The next two reads return A5 and 5A at 39 and 45 ns.
-/

namespace LeanVHDLTest.Examples.AsyncFIFO

/-- An asynchronous reset flushes the pointers while the RAM retains its contents. -/
vhdl restart where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal wclk, rclk : bit;
    signal reset : bit := '1';
    signal push, pop, full, empty : boolean;
    signal din, dout : unsigned(7 downto 0) := (others => '0');
  begin
    fifo : entity work.async_fifo
      port map (
        wclk  => wclk,
        rclk  => rclk,
        reset => reset,
        push  => push,
        pop   => pop,
        din   => din,
        dout  => dout,
        full  => full,
        empty => empty
      );

    wclk <= not wclk after 2 ns when now < 52 ns else '0';
    rclk <= not rclk after 3 ns when now < 54 ns else '0';
    reset <= '0' after 1 ns, '1' after 16 ns, '0' after 20 ns;
    push <= true, false after 28 ns;
    pop <= true after 17 ns;
    din <= x"11", x"22" after 4 ns, x"33" after 8 ns, x"44" after 12 ns,
           x"FF" after 16 ns, x"A5" after 20 ns, x"5A" after 24 ns;

    process
    begin
      wait for 15 ns;
      assert full and not empty report "queue did not fill" severity failure;
      wait for 2 ns;
      assert not full and empty report "asynchronous reset missed" severity failure;
      wait for 15 ns;
      assert empty and dout = x"00" report "pre-reset word escaped" severity failure;
      wait for 2 ns;
      assert not empty and dout = x"00" report "wrong pointer latency" severity failure;
      wait for 6 ns;
      assert not empty and dout = x"A5" report "first word after reset" severity failure;
      wait for 6 ns;
      assert empty and dout = x"5A" report "second word after reset" severity failure;
      wait for 6 ns;
      assert empty and dout = x"5A" report "read on empty changed output" severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl restart (imports := [design])

end LeanVHDLTest.Examples.AsyncFIFO
