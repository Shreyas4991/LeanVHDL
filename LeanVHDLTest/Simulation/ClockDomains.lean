/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.AsyncFIFO.Restart
import LeanVHDLTest.Simulation.Composite

/-!
# Independent clocks, backpressure and memory visibility

The FIFO under test crosses Gray pointers between two clock domains.
The checker counts accepted transfers without wrapping, samples the
remote counts twice and derives the expected flags from those counts.
Each byte is determined by its position, independently of RAM contents.
A separate RAM bench orders two edges within one physical instant.
-/

namespace LeanVHDLTest.ClockDomains

open Examples.AsyncFIFO Composite

/-- Run a bursty reader against a writer that holds its input while full. -/
vhdl exercise where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity exercise is
    generic (bits : positive; w_half, r_half, skew, last_read : time);
  end entity;

  architecture sim of exercise is
    constant depth : positive := 2 ** bits;
    constant count : positive := 48;
    signal wclk, rclk : bit;
    signal reset : bit := '1';
    signal done, push, pop, full, empty : boolean;
    signal din, dout : unsigned(7 downto 0) := (others => '0');

    function payload(n : natural) return unsigned is
    begin
      return to_unsigned((37 * n + 11) mod 256, 8);
    end function;
  begin
    fifo : entity work.async_fifo generic map (bits)
      port map (wclk, rclk, reset, push, pop, din, dout, full, empty);

    wclk <= not wclk after w_half when not done else '0';
    process
    begin
      wait for skew;
      while not done loop
        rclk <= not rclk after r_half;
        wait for r_half;
      end loop;
      wait;
    end process;

    process
      variable writes, reads, w_first, w_seen, r_first, r_seen : natural := 0;
      variable blocked, starved, held, simultaneous, cycles : natural := 0;
      variable writing, reading, w_edge, r_edge : boolean;
      variable result : unsigned(7 downto 0) := (others => '0');

      procedure check_outputs is
      begin
        assert full = (writes = r_seen + depth) report "wrong full flag" severity failure;
        assert empty = (reads = w_seen) report "wrong empty flag" severity failure;
        assert dout = result report "data lost, reordered or changed without a read" severity failure;
      end procedure;

      -- Sample both old counts before either simultaneous transfer takes effect.
      procedure sample_pointers is
      begin
        if w_edge then
          r_seen := r_first;
          r_first := reads;
        end if;
        if r_edge then
          w_seen := w_first;
          w_first := writes;
        end if;
      end procedure;

      procedure transfer is
      begin
        if writing then
          writes := writes + 1;
        elsif w_edge and push then
          blocked := blocked + 1;
        end if;
        if reading then
          result := payload(reads);
          reads := reads + 1;
        elsif r_edge and pop then
          starved := starved + 1;
        elsif r_edge and not empty then
          held := held + 1;
        end if;
        assert reads <= writes and writes <= reads + depth report "occupancy outside RAM" severity failure;
      end procedure;
    begin
      wait for 100 ps;
      check_outputs;
      reset <= '0';
      push <= true;
      pop <= true;
      din <= payload(0);
      for step in 1 to 1600 loop
        wait on wclk, rclk for 10 ns;
        assert wclk'event or rclk'event report "clock stopped" severity failure;
        w_edge := rising_edge(wclk);
        r_edge := rising_edge(rclk);
        if not (w_edge or r_edge) then next; end if;
        check_outputs;
        writing := w_edge and push and not full;
        reading := r_edge and pop and not empty;
        if w_edge and r_edge then simultaneous := simultaneous + 1; end if;
        sample_pointers;
        transfer;
        -- All clock separations in the tests are zero or at least 50 ps.
        wait for 10 ps;
        check_outputs;
        exit when reads = count;
        if r_edge then cycles := cycles + 1; end if;
        push <= writes < count;
        din <= payload(writes);
        pop <= cycles mod 13 < 7;
      end loop;
      assert reads = count and writes = count and empty report "did not drain" severity failure;
      assert blocked > 0 and starved > 0 and held > 0 report "missing stall coverage" severity failure;
      assert (simultaneous > 0) = (skew = 0 ns) report "wrong edge overlap" severity failure;
      assert now = last_read + 10 ps report "incorrect final read time" severity failure;
      done <= true;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Check readback on the write edge and one delta on either side of it. -/
vhdl collision where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal wclk, rclk : bit;
    signal store, fetch : boolean := true;
    signal waddr, raddr : unsigned(1 downto 0) := "01";
    signal din, dout : unsigned(7 downto 0) := (others => '0');
  begin
    ram : entity work.word_ram generic map (2)
      port map (wclk, rclk, store, fetch, waddr, raddr, din, dout);

    process
      procedure idle is
      begin
        wclk <= '0';
        rclk <= '0';
        wait for 1 ns;
      end procedure;
    begin
      din <= x"11";
      idle;
      wclk <= '1';
      wait for 1 ns;
      idle;
      din <= x"22";
      wclk <= '1';
      rclk <= '1';
      wait for 0 ns;
      wait for 0 ns;
      assert dout = x"11" report "simultaneous read saw new data" severity failure;
      idle;
      din <= x"33";
      wclk <= '1';
      wait for 0 ns;
      rclk <= '1';
      wait for 0 ns;
      wait for 0 ns;
      assert dout = x"33" report "late read missed new data" severity failure;
      idle;
      din <= x"44";
      rclk <= '1';
      wait for 0 ns;
      wclk <= '1';
      wait for 0 ns;
      assert dout = x"33" report "early read saw later write" severity failure;
      idle;
      waddr <= "10";
      din <= x"55";
      rclk <= '1';
      wclk <= '1';
      wait for 1 ns;
      assert dout = x"44" report "independent addresses interfered" severity failure;
      idle;
      store <= false;
      raddr <= "10";
      din <= x"66";
      rclk <= '1';
      wclk <= '1';
      wait for 1 ns;
      assert dout = x"55" report "second address lost its word" severity failure;
      idle;
      rclk <= '1';
      wait for 1 ns;
      assert dout = x"55" report "disabled write changed memory" severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Physical schedule of one clock, with rising edges numbered from zero. -/
private structure Clock where
  /-- Time of the first rising edge in picoseconds. -/
  firstPs : Nat
  /-- Separation of successive rising edges in picoseconds. -/
  periodPs : Nat

/-- Convert an edge number to its physical time. -/
private def Clock.time (clk : Clock) (edge : Nat) : Nat :=
  clk.firstPs + edge * clk.periodPs

/-- The receiving clock must sample a change twice before it can act on it.
An edge coincident with the change samples the old pointer. -/
private def Clock.usableEdge (clk : Clock) (changePs : Nat) : Nat :=
  let firstLater := if changePs < clk.firstPs then 0 else
    (changePs - clk.firstPs) / clk.periodPs + 1
  firstLater + 2

/-- Predict the final transfer without inspecting the simulated flags or
pointers. Word i needs a free slot from read i - depth. The reader can
accept it only in the first seven slots of each thirteen-edge period. -/
private def lastReadPs (writer reader : Clock) (depth : Nat) : Nat := Id.run do
  let mut reads : Array Nat := #[]
  let mut nextWrite := 0
  let mut nextRead := 0
  for i in [:48] do
    if i ≥ depth then
      nextWrite := max nextWrite (writer.usableEdge reads[i - depth]!)
    nextRead := max nextRead (reader.usableEdge (writer.time nextWrite))
    let phase := nextRead % 13
    if phase ≥ 7 then nextRead := nextRead + (13 - phase)
    reads := reads.push (reader.time nextRead)
    nextWrite := nextWrite + 1
    nextRead := nextRead + 1
  return reads.back!

/-- Supply the same clock periods and phase to both simulators. -/
private def stream (label : String) (bits writeHalfNs readHalfNs skewPs : Nat) : Case :=
  let writer : Clock := ⟨writeHalfNs * 1000, writeHalfNs * 2000⟩
  let reader : Clock := ⟨readHalfNs * 1000 + skewPs, readHalfNs * 2000⟩
  let finish := lastReadPs writer reader (2 ^ bits)
  let bench := s!"entity bench is
end entity;

architecture sim of bench is
begin
  check_fifo : entity work.exercise
    generic map ({bits}, {writeHalfNs} ns, {readHalfNs} ns, {skewPs} ps, {finish} ps);
end architecture;"
  let source := String.intercalate "\n\n" [design.source, exercise.source, bench]
  {label, source, expected := .complete}

/-- Each stream transfers 48 bytes and must encounter both blocked reads
and blocked writes. The two shifted readers lead or lag by 50 ps. -/
def cases : List Case :=
  [stream "fastWriter" 2 1 3 0,
   stream "fastReader" 2 3 1 0,
   stream "partialOverlap" 2 3 5 0,
   stream "readAfterWrite" 3 1 3 50,
   stream "readBeforeWrite" 3 1 3 1950,
   stream "lockstep" 3 1 1 0,
   stream "twoWords" 1 1 1 0,
   {label := "resetFull", source := design.source ++ "\n\n" ++ restart.source, expected := .complete},
   {label := "ramCollision", source := design.source ++ "\n\n" ++ collision.source, expected := .complete}]

end LeanVHDLTest.ClockDomains
