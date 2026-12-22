/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Delay.Cancellation
import LeanVHDLTest.Examples.LeanFiles.Delay.Inertial
import LeanVHDLTest.Examples.LeanFiles.Delay.Rejection
import LeanVHDLTest.Examples.LeanFiles.Delay.Transport

/-!
# Delay and waveform regression tests

The tests compare every transition against its expected time and delta.
They also examine the pending driver queues before a transaction commits,
when cancellation can still change the outcome.
-/

namespace LeanVHDLTest.DelayTests

open LeanVHDL LeanVHDL.ResolvedCore

/-- Fail the suite on an unexpected driver or scheduler observation. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- All timing examples start low and alternate levels at the listed nanoseconds. -/
private def transitions (trace : Simulation.Trace) (name : String) (times : List Nat) :
    IO Unit := do
  let expected := (0 :: times).zipIdx.map fun (ns, i) =>
    (Simulation.Instant.mk (Duration.of ns .ns).timeFs 0, Semantic.Value.enumeration (i % 2))
  ensure (trace.history name == some expected) s!"unexpected {name}: {repr (trace.history name)}"

/-- At the default limit the rising edge has already committed. A longer
propagation delay leaves the edge pending at the explicit rejection cutoff. -/
private def pulses : IO Unit := do
  let transport ← IO.ofExcept (LeanVHDL.trace Examples.Delay.Transport.source)
  transitions transport "pulse" [1, 5, 11, 16, 22, 28]
  transitions transport "shifted" [6, 10, 16, 21, 27, 33]
  let inertial ← IO.ofExcept (LeanVHDL.trace Examples.Delay.Inertial.source)
  transitions inertial "shifted" [6, 10, 16, 21, 27, 33]
  transitions inertial "filtered" [16, 21, 27, 33]
  let explicit ← IO.ofExcept (LeanVHDL.trace Examples.Delay.Rejection.source)
  transitions explicit "shifted" [11, 15, 21, 26, 32, 38]
  transitions explicit "filtered" [32, 38]
  let revision ← IO.ofExcept (LeanVHDL.trace Examples.Delay.Cancellation.source)
  transitions revision "reference" [5, 8, 12]
  transitions revision "revised" [5, 10]

/-- An equal-valued suffix is retained only back to the first different
transaction. Later new transactions survive even inside the rejection window. -/
private def marking : IO Unit := do
  let tx (t n : Nat) : Simulation.Transaction := ⟨t, some (.enumeration n)⟩
  let off (t : Nat) : Simulation.Transaction := ⟨t, none⟩
  ensure (Simulation.Transaction.project [off 3, tx 4 0, off 5] (off 7) [] 5 ==
    [off 5, off 7]) "null transactions must compare equal only to one another"
  let old := [tx 1 0, tx 3 1, tx 4 0, tx 5 1, tx 6 1, tx 8 0, tx 10 1]
  let first := tx 8 1
  let later := [tx 9 0]
  ensure (Simulation.Transaction.project old first later 5 ==
    [tx 1 0, tx 5 1, tx 6 1, first, tx 9 0]) "incorrect inertial marking"
  ensure (Simulation.Transaction.project old first later 0 ==
    old.take 5 ++ [first, tx 9 0]) "transport retained a superseded transaction"

/-- Each vector leaf has its own queue. One pending edge survives while
the other is cancelled. A single assignment preserves all its new edges. -/
private def vectors : IO Unit := do
  let result ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal pair : bit_vector(1 downto 0) := "00";
      signal pulse : bit;
    begin
      pulse <= '1' after 5 ns, '0' after 6 ns;
      process begin
        pair <= "11" after 5 ns;
        wait for 1 ns;
        pair <= "10" after 5 ns;
        wait;
      end process;
    end architecture;
  |]))
  transitions result "pulse" [5, 6]
  let some [(_, _), (instant, value)] := result.history "pair"
    | throw (IO.userError "unexpected partial cancellation")
  ensure (instant == ⟨5000000, 0⟩ && value == .array [.enumeration 1, .enumeration 0])
    "vector transactions were projected as a single unit"

/-- Two simultaneous input events and a timeout resume the process once.
The second wait cannot consume those same events or leave an old deadline. -/
private def simultaneous : IO Unit := do
  let tree := ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal a, b, result : bit;
    begin
      a <= '1' after 2 ns;
      b <= '1' after 2 ns;
      process begin
        wait on a, b for 2 ns;
        result <= a and b;
        wait on a, b;
        result <= '0';
        wait;
      end process;
    end architecture;
  |])
  let first ← IO.ofExcept (LeanVHDL.trace tree)
  let second ← IO.ofExcept (LeanVHDL.trace tree)
  ensure (first == second && first.completion == .quiescent) "nondeterministic simulation"
  ensure (first.instants == #[{}, ⟨2000000, 0⟩, ⟨2000000, 1⟩] &&
    first.history "result" == some [({}, .enumeration 0), (⟨2000000, 1⟩, .enumeration 1)])
    "a simultaneous timeout and events must resume once after the batch"

/-- Delays depending on a signal can only be checked at execution time.
A rejection limit larger than the first delay is an error. -/
private def invalidLimit : IO Unit := do
  let tree := ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal width : time := 6 ns;
      signal q : bit;
    begin
      q <= reject width inertial '1' after 5 ns;
    end architecture;
  |])
  let .error [d] := Simulation.runFiles [{name := "limit", tree}] {entity := "bench"}
    | throw (IO.userError "expected invalid rejection limit")
  ensure (d.code == .invalidLiteral && d.origin.span.isSome)
    s!"expected a rejection diagnostic at the assignment, received {repr d}"

/-- Run the waveform, cancellation and simultaneous wake-up checks. -/
def run : IO Unit := do
  pulses
  marking
  vectors
  simultaneous
  invalidLimit
  IO.println "Delay tests passed for pulse widths, cancellation, driver queues and replay."

end LeanVHDLTest.DelayTests
