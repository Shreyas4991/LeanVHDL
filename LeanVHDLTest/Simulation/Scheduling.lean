/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Scheduling.Attributes
import LeanVHDLTest.Examples.LeanFiles.Scheduling.Postponed

/-!
# Postponed execution and implicit signal regressions

The tests use observable assignments to identify the exact delta in which
each observer woke. They also check timer replacement, illegal postponed
updates, quiescence and limits when only attribute timers remain.
-/

namespace LeanVHDLTest.SchedulingTests

open LeanVHDL LeanVHDL.ResolvedCore

/-- Compare every transition of a binary signal or Boolean indicator.
Each sample gives nanoseconds, delta index and the enumeration position. -/
private def check (trace : Simulation.Trace) (name : String)
    (samples : List (Nat × Nat × Nat)) : IO Unit := do
  let expected := samples.map fun (ns, delta, level) =>
    (Simulation.Instant.mk (Duration.of ns .ns).timeFs delta, Semantic.Value.enumeration level)
  unless trace.history name == some expected do
    throw (IO.userError s!"unexpected {name} in fs: {repr (trace.history name)}")

/-- Suppress unchanged transactions in the event stream while preserving
their effect on the quiet timer and transaction toggle. -/
private def attributes : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.Scheduling.Attributes.source)
  check trace "line" [(0, 0, 0), (2, 0, 1), (8, 0, 0)]
  check trace "toggle" [(0, 0, 0), (2, 1, 1), (4, 1, 0), (8, 1, 1)]
  check trace "copy" [(0, 0, 0), (4, 1, 1), (10, 1, 0)]
  check trace "settled" [(0, 0, 1), (2, 1, 0), (5, 1, 1), (8, 1, 0), (11, 1, 1)]
  check trace "idle" [(0, 0, 1), (2, 1, 0), (7, 1, 1), (8, 1, 0), (11, 1, 1)]
  unless trace.completion == .quiescent do throw (IO.userError "attribute timers did not drain")

set_option linter.style.emptyLine false in
/-- A new event on the expiry boundary replaces the pending TRUE. A wait
can resume on the timer alone, independently of any later input changes. -/
private def expiry : IO Unit := do
  let result ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x, woke, toggled : bit;
      signal settled : boolean := true;
    begin
      x <= '1' after 1 ns, '0' after 4 ns;
      process(all) begin
        settled <= x'stable(3 ns);
      end process;
      process begin
        wait until x'stable(3 ns);
        woke <= '1';
        wait;
      end process;
      process(x'transaction) begin
        toggled <= x'transaction;
      end process;
    end architecture;
  |]))
  check result "settled" [(0, 0, 1), (1, 1, 0), (7, 1, 1)]
  check result "woke" [(0, 0, 0), (7, 1, 1)]
  check result "toggled" [(0, 0, 0), (1, 1, 1), (4, 1, 0)]

set_option linter.style.emptyLine false in
/-- Zero intervals restore in the following delta. A zero-delay copy
follows the same schedule as an ordinary transport assignment. -/
private def zeroIntervals : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x, copy, seen : bit;
      signal settled, idle : boolean := true;
    begin
      x <= '1' after 2 ns, '1' after 4 ns;
      settled <= x'stable;
      idle <= x'quiet;
      copy <= x'delayed;
      process begin
        wait on x'quiet;
        wait on x'quiet;
        seen <= '1';
        wait;
      end process;
    end architecture;
  |]))
  check trace "copy" [(0, 0, 0), (2, 2, 1)]
  check trace "settled" [(0, 0, 1), (2, 1, 0), (2, 2, 1)]
  check trace "idle" [(0, 0, 1), (2, 1, 0), (2, 2, 1), (4, 1, 0), (4, 2, 1)]
  check trace "seen" [(0, 0, 0), (2, 2, 1)]

set_option linter.style.emptyLine false in
/-- Nested attributes update after their dependencies. Clock functions can
listen to an implicit signal and a vector transaction toggles only once. -/
private def nested : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal pins : bit_vector(1 downto 0) := "00";
      signal toggle, seen, first : bit;
      signal delayed_idle : boolean := true;
    begin
      pins <= "11" after 1 ns, "10" after 2 ns;
      toggle <= pins'transaction;
      first <= pins(1)'transaction;
      delayed_idle <= pins'delayed(3 ns)'stable(2 ns);
      process begin
        wait until rising_edge(pins'transaction);
        seen <= '1';
        wait;
      end process;
    end architecture;
  |]))
  check trace "toggle" [(0, 0, 0), (1, 1, 1), (2, 1, 0)]
  check trace "first" [(0, 0, 0), (1, 1, 1), (2, 1, 0)]
  check trace "seen" [(0, 0, 0), (1, 1, 1)]
  check trace "delayed_idle" [(0, 0, 1), (4, 1, 0), (7, 1, 1)]

/-- Ordinary and postponed observers sample opposite sides of the two
propagation deltas following the same clock event. -/
private def postponed : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.Scheduling.Postponed.source)
  check trace "data_out" [(0, 0, 0), (2, 2, 1), (6, 2, 0)]
  check trace "early" [(0, 0, 0)]
  check trace "settled" [(0, 0, 0), (3, 0, 1)]

set_option linter.style.emptyLine false in
/-- VHDL-2008 §10.2, note 2. A successful wait stays resumed even if its
condition is false when the postponed process executes. Read the edge
predicate again in the body to distinguish the two instants. -/
private def postponedEdge : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal clk, stage, captured : bit;
      signal edge_now : boolean := true;
    begin
      clk <= '1' after 2 ns;
      stage <= clk;
      postponed process begin
        wait until rising_edge(clk);
        captured <= stage after 1 ns;
        edge_now <= clk'event after 1 ns;
        wait;
      end postponed process;
    end architecture;
  |]))
  check trace "captured" [(0, 0, 0), (3, 0, 1)]
  check trace "edge_now" [(0, 0, 1), (3, 0, 0)]

set_option linter.style.emptyLine false in
/-- An expired timeout cannot keep a postponed process from running.
The process reads the settled value and a later scheduled write is legal. -/
private def timedObserver : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x, y, captured, mirrored : bit;
    begin
      x <= '1' after 3 ns;
      y <= x;
      postponed mirrored <= y after 1 ns;
      observer: postponed process begin
        wait for 3 ns;
        captured <= y after 1 ns;
        wait;
      end postponed process;
    end architecture;
  |]))
  check trace "captured" [(0, 0, 0), (4, 0, 1)]
  check trace "mirrored" [(0, 0, 0), (4, 0, 1)]
  unless trace.completion == .quiescent do throw (IO.userError "obsolete postponed wake-up")

set_option linter.style.emptyLine false in
/-- Three deltas wake a postponed observer only once. The second wait
starts at settlement and cannot consume another event from the same time. -/
private def coalescing : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal a, b, c, sampled, duplicate : bit;
    begin
      a <= '1' after 1 ns;
      b <= a;
      c <= b;
      postponed process begin
        wait on a, b, c for 2 ns;
        sampled <= c after 1 ns;
        wait on a, b, c;
        duplicate <= '1' after 1 ns;
        wait;
      end postponed process;
    end architecture;
  |]))
  check trace "sampled" [(0, 0, 0), (2, 0, 1)]
  check trace "duplicate" [(0, 0, 0)]

set_option linter.style.emptyLine false in
/-- A signal parameter bound to an implicit signal remains live across a
procedure wait. Its event must wake the caller even on a same-value write. -/
private def signalParameter : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x, observed : bit;
      procedure watch(signal toggled : in bit; signal q : out bit) is
      begin
        wait on toggled;
        q <= toggled;
      end procedure;
    begin
      x <= '0' after 1 ns, '1' after 2 ns;
      process begin
        watch(x'transaction, observed);
      end process;
    end architecture;
  |]))
  check trace "observed" [(0, 0, 0), (1, 1, 1), (2, 1, 0)]

/-- Require a native diagnostic at a source location, including on limit exhaustion. -/
private def rejects (tree : VHDLFrontEnd.CST.Tree) (code : ErrorCode)
    (limits : Simulation.Limits := {}) : IO Unit := do
  let .error [d] := Simulation.runFiles [{name := "scheduling", tree}] {entity := "bench"} limits
    | throw (IO.userError s!"expected {repr code}")
  unless d.code == code && d.origin.span.isSome do
    throw (IO.userError s!"expected {repr code} at the source, received {repr d}")

set_option linter.style.emptyLine false in
/-- A postponed continuation cannot introduce another delta. An attribute
timer is scheduled work and counts against simulation limits. -/
private def diagnostics : IO Unit := do
  rejects ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x, y : bit;
    begin
      x <= '1' after 1 ns;
      postponed process(x) begin
        if x = '1' then y <= x; end if;
      end postponed process;
    end architecture;
  |]) .postponedDelta
  rejects ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
    begin
      postponed process begin
        wait for 1 ns;
        wait for 0 ns;
      end postponed process;
    end architecture;
  |]) .postponedDelta
  rejects ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x : bit;
    begin
      x <= '1';
      process begin
        wait until x'stable;
        wait;
      end process;
    end architecture;
  |]) .deltaLimit {maxDeltas := 1}
  rejects ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x : bit;
      signal span : time := 1 ns;
    begin
      process begin
        wait until x'quiet(span);
      end process;
    end architecture;
  |]) .typeMismatch

/-- Run native checks for scheduled attributes and the postponed phase. -/
def run : IO Unit := do
  attributes
  expiry
  zeroIntervals
  nested
  postponed
  postponedEdge
  timedObserver
  coalescing
  signalParameter
  diagnostics
  IO.println "Scheduling tests passed for implicit signals and postponed execution."

end LeanVHDLTest.SchedulingTests
