/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.AsyncFIFO.Pause
import LeanVHDLTest.Simulation.Composite
import LeanVHDLTest.Simulation.FIFOChain.Model

/-!
# Checking a three-clock FIFO chain under backpressure

Every active edge checks transfers against a Lean schedule. The observer
samples requests before the update and checks the bridge and output byte
after the update. Each clock can stop independently.
-/

namespace LeanVHDLTest.FIFOChain

open Examples.AsyncFIFO Composite

/-- Generate all three clocks in the same delta, even when edges coincide. -/
private def drive (name : String) (c : Clock) : String :=
  s!"  process
  begin
    while now < finish loop
      wait for {c.half} ns;
      if now < {c.stop} ns or now >= {c.resume} ns then {name} <= '1'; end if;
      wait for {c.half} ns;
      {name} <= '0';
    end loop;
    wait;
  end process;"

/-- Append an unreachable deadline to detect extra transfers after the last byte. -/
private def times (edges : Array Nat) : String :=
  "(" ++ String.intercalate ", " (edges.toList.map fun t => s!"{t} ns") ++ ", time'high)"

/-- A source that holds each input until accepted and a continuously ready sink. -/
private def harness (s : Schedule) : String :=
  s!"library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

entity bench is
end entity;

architecture sim of bench is
  constant count : positive := {s.reads.size};
  constant finish : time := {s.reads.back! + 40} ns;
  type deadlines is array (0 to count) of time;
  constant writes : deadlines := {times s.writes};
  constant fetches : deadlines := {times s.fetches};
  constant sends : deadlines := {times s.sends};
  constant reads : deadlines := {times s.reads};
  signal a, b, c : bit;
  signal reset : bit := '1';
  signal push, full, empty, pending, fetch, send : boolean;
  signal din, dout : unsigned(7 downto 0);

  function payload(n : natural) return unsigned is
  begin
    return to_unsigned((53 * n + 21) mod 256, 8);
  end function;
begin
  dut : entity work.fifo_chain
    port map (a, b, c, reset, push, true, din, dout, full, empty, pending, fetch, send);

  reset <= '0' after 100 ps;"

/-- Check the transfer times at all four boundaries, including idle edges. -/
private def observe : String :=
  "  process
    variable w, f, s, r : natural := 0;
    variable last : unsigned(7 downto 0) := (others => '0');

    procedure check_transfer(active : boolean; expected : deadlines;
                             variable n : inout natural; label_text : string) is
    begin
      assert active = (now = expected(n)) report label_text severity failure;
      if active then n := n + 1; end if;
    end procedure;
  begin
    din <= payload(0);
    push <= true;
    while now < finish loop
      wait on a, b, c for 20 ns;
      if rising_edge(a) then
        check_transfer(push and not full, writes, w, \"wrong source acceptance\");
        din <= payload(w);
        push <= w < count;
      end if;
      if rising_edge(b) then
        check_transfer(fetch, fetches, f, \"wrong bridge fetch\");
        check_transfer(send, sends, s, \"wrong bridge send\");
      end if;
      if rising_edge(c) then
        if not empty then last := payload(r); end if;
        check_transfer(not empty, reads, r, \"wrong sink delivery\");
      end if;
      wait for 10 ps;
      assert pending = (f = s + 1) report \"incorrect bridge occupancy\" severity failure;
      assert dout = last report \"output lost, duplicated or changed while idle\" severity failure;
    end loop;
    assert w = count and f = count and s = count and r = count and empty and not full
      report \"incomplete transfer\" severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Reset after one byte reaches the second FIFO and another is held by
the stopped bridge. Neither may escape when the clock resumes. -/
vhdl flush where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a, b, c : bit;
    signal reset : bit := '1';
    signal push, full, empty, pending, fetch, send : boolean;
    signal din, dout : unsigned(7 downto 0);
  begin
    dut : entity work.fifo_chain
      port map (a, b, c, reset, push, true, din, dout, full, empty, pending, fetch, send);

    a <= not a after 2 ns when now < 140 ns else '0';
    c <= not c after 5 ns when now < 140 ns else '0';
    b <= not b after 3 ns when now < 24 ns or (now >= 60 ns and now < 140 ns)
         else '1' after 39 ns when now = 24 ns else '0';
    reset <= '0' after 1 ns, '1' after 40 ns, '0' after 44 ns;
    push <= true, false after 16 ns, true after 44 ns, false after 48 ns;
    din <= x"3C", x"A5" after 44 ns;

    process
    begin
      wait for 39 ns;
      assert pending and not empty report "missing reset precondition" severity failure;
      wait for 2 ns;
      assert not pending and not full and empty report "reset missed stopped bridge" severity failure;
      for i in 1 to 10 loop
        wait until rising_edge(c);
        assert empty = (now /= 105 ns) report "stale or missing byte after reset" severity failure;
        wait for 1 ns;
        if now < 105 ns then
          assert dout = x"00" report "pre-reset byte escaped" severity failure;
        else
          assert dout = x"A5" report "first post-reset byte lost" severity failure;
        end if;
      end loop;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Share the existing FIFO design and the exact same stimulus with GHDL. -/
private def fixture (label bench : String) : Case :=
  {label, source := String.intercalate "\n\n" [design.source, chain.source, bench], expected := .complete}

/-- Each stream wraps both RAM addresses six times. -/
private def stream (label : String) (source link sink : Clock) : Case :=
  let s := predict source link sink 24
  fixture label <| String.intercalate "\n\n"
    [harness s, drive "a" source, drive "b" link, drive "c" sink, observe]

/-- Exercise stops in each domain, simultaneous restarts and coincident transfers. -/
def cases : List Case :=
  [fixture "pauseWaveform" pause.source,
   fixture "resetStopped" flush.source,
   stream "sourceStop" {half := 3, stop := 42, resume := 180} {half := 2} {half := 1},
   stream "linkStop" {half := 2} {half := 3, stop := 32, resume := 125} {half := 5},
   stream "sinkStop" {half := 1} {half := 2} {half := 3, stop := 28, resume := 155},
   stream "restartTogether" {half := 1, stop := 32, resume := 105}
     {half := 3, stop := 49, resume := 105} {half := 5, stop := 36, resume := 105},
   stream "lockstepChain" {half := 2} {half := 2} {half := 2}]

end LeanVHDLTest.FIFOChain
