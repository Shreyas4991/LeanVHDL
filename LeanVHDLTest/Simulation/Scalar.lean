/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Tests.Fixtures
import LeanVHDLTest.Examples.LeanFiles.Clock
import LeanVHDLTest.Examples.LeanFiles.DeltaChain
import LeanVHDLTest.Examples.LeanFiles.Hierarchy

/-!
# Timed and delta-cycle simulation tests

The examples start from VHDL quotations and exercise initialization, process
suspension, driver updates, port propagation and bounded execution. Separate
checks on individual cycles distinguish events from same-value transactions.
-/

namespace LeanVHDLTest.SimulationTests

open LeanVHDL LeanVHDL.ResolvedCore

/-- Turn an unexpected diagnostic into a test failure with the source position. -/
private def must (result : Result α) : IO α :=
  IO.ofExcept (result.mapError reprStr)

/-- Report a failed observation in the native suite. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- All test designs use an entity called bench as their top. -/
private def elaborate (tree : VHDLFrontEnd.CST.Tree) : IO Semantic.Concurrent.CheckedDesign :=
  must (Semantic.Concurrent.elaborateFiles [{name := "simulation", tree}] {entity := "bench"})

/-- Require a failure in the simulation phase, including a source span. -/
private def rejects (code : ErrorCode) (result : Result α) : IO Diagnostic := do
  let .error [diagnostic] := result | throw (IO.userError s!"expected {repr code}")
  ensure (diagnostic.code == code && diagnostic.origin.span.isSome)
    s!"expected {repr code} with a source span, got {repr diagnostic}"
  return diagnostic

/-- Compare an entire binary waveform, including its initial sample. -/
private def checkBits (trace : Simulation.Trace) (path : String)
    (samples : List (Nat × Nat)) : IO Unit := do
  let actual := trace.samples path
  let expected := samples.map fun (delta, bit) => (delta, Semantic.Value.enumeration bit)
  ensure (actual == some expected) s!"unexpected samples for {path}: {repr actual}"

/--
info: 0 fs     Δ0  Δ1  Δ2  Δ3
bench.c   0   0   0   1
-/
#guard_msgs in
#trace_vhdl Examples.DeltaChain.source "c" (top := "bench")

/--
info: Time       0 ns  5 ns  10 ns
bench.clk     0     1      0
-/
#guard_msgs in
#trace_vhdl Examples.Clock.source "clk" (top := "bench") (until := 10 ns)

/--
info: Time       0 ns  5 ns  10 ns  12.5 ns
bench.clk     0     1      0        0
-/
#guard_msgs in
#trace_vhdl Examples.Clock.source "clk" (unit := NS) (until := 0.0125 us)

/-- error: stop time must be a whole number of femtoseconds -/
#guard_msgs in
#trace_vhdl Examples.Clock.source (until := 0.1 fs)

/-- error: expected fs, ps, ns, us, ms, sec, min or hr -/
#guard_msgs in
#trace_vhdl Examples.Clock.source (unit := ticks)

set_option linter.style.emptyLine false in
/-- The terminal and Infoview use the same labels and effective values.
A process ending in a wait on a signal resumes when that signal changes. -/
private def display : IO Unit := do
  let source := [vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      type phase is (cold, warm);
      signal status : phase := cold;
      signal count : integer range 0 to 4 := 0;
      signal a, b : bit := '0';
    begin
      status <= warm;
      count <= 2;
      a <= '1';
      process begin b <= a; wait on a; end process;
    end;
  |]
  let result ← IO.ofExcept (LeanVHDL.trace source)
  checkBits result "b" [(0, 0), (2, 1)]
  let view ← IO.ofExcept (Widgets.Waveform.ofTrace result)
  ensure (view.rows.map (·.path) == #["bench.status", "bench.count", "bench.a", "bench.b"])
    "waveform lost signal paths or order"
  ensure (view.rows.map (·.binary) == #[false, false, true, true]) "wrong waveform styles"
  ensure (view.rows.map (fun row => row.samples.map (·.value)) ==
    #[#["cold", "warm"], #["0", "2"], #["0", "1"], #["0", "1"]])
    "incorrect labels or redundant samples"
  let .error _ := Widgets.Waveform.ofTrace result "missing"
    | throw (IO.userError "unknown signal selected")

/-- Check all three deltas, the inclusive limit and the public single-step API. -/
private def chain : IO Unit := do
  let checked ← elaborate Examples.DeltaChain.source
  let initial ← must (Simulation.start checked)
  ensure (initial.trace.events.isEmpty && initial.trace.lastDelta == 0 &&
    initial.drivers == #[.enumeration 0, .enumeration 0, .enumeration 0] &&
    initial.pending.size == 3) "initialization committed a transaction early"
  let first ← must (Simulation.step initial)
  checkBits first.trace "bench.a" [(0, 0), (1, 1)]
  checkBits first.trace "bench.b" [(0, 0)]
  let last ← must (Simulation.step (← must (Simulation.step first)))
  ensure last.quiescent "chain did not settle at delta 3"
  let trace ← must (Simulation.run checked {maxDeltas := 3})
  let embedded ← IO.ofExcept (LeanVHDL.trace Examples.DeltaChain.source)
  ensure (trace == last.trace && trace == embedded)
    "step, run and runFiles disagree"
  ensure ((← must (Simulation.step last)).trace == trace) "quiescent step advanced time"
  ensure (trace.lastDelta == 3 && trace.events.size == 3 &&
    trace.events.all (·.timeFs == 0)) "unexpected cycle or event count"
  checkBits trace "bench.a" [(0, 0), (1, 1)]
  checkBits trace "bench.b" [(0, 0), (2, 1)]
  checkBits trace "bench.c" [(0, 0), (3, 1)]
  discard (rejects .deltaLimit (Simulation.run checked {maxDeltas := 2}))

set_option linter.style.emptyLine false in
/-- The order of concurrent statements must not expose a partially updated net. -/
private def simultaneous : IO Unit := do
  let checked ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal a, b, same, both : bit;
    begin
      same <= a xor b;
      process(all) begin
        if a = '1' then both <= b; else both <= '0'; end if;
      end process;
      b <= transport '1' after 0 ns;
      a <= '1';
    end;
  |])
  let trace ← must (Simulation.run checked)
  checkBits trace "bench.a" [(0, 0), (1, 1)]
  checkBits trace "bench.b" [(0, 0), (1, 1)]
  checkBits trace "bench.same" [(0, 0)]
  checkBits trace "bench.both" [(0, 0), (2, 1)]
  ensure (trace.events.size == 3 && trace.lastDelta == 2) "simultaneous events were serialized"

set_option linter.style.emptyLine false in
/-- Consecutive writes replace the pending transaction. A signal read by the
same process still returns its previous value until the next delta. -/
private def sequential : IO Unit := do
  let checked ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal a, b, c : bit;
    begin
      process begin a <= '1'; b <= a; a <= '0'; wait; end process;
      process(a) begin c <= not c; end process;
    end;
  |])
  let trace ← must (Simulation.run checked)
  checkBits trace "bench.a" [(0, 0)]
  checkBits trace "bench.b" [(0, 0)]
  checkBits trace "bench.c" [(0, 0), (1, 1)]
  ensure (trace.lastDelta == 1) "same-value transaction triggered a process"
  let stable ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is signal x : bit; begin x <= x; end;
  |])
  let quiet ← must (Simulation.run stable {maxDeltas := 1})
  ensure (quiet.lastDelta == 1 && quiet.events.isEmpty) "unchanged signal emitted an event"

/-- A direct port connection adds no delta. A dynamic input expression has its
own implicit assignment and evaluates in the enclosing architecture. -/
private def hierarchy : IO Unit := do
  let source := Examples.Hierarchy.source
  let .error _ := LeanVHDL.trace source
    | throw (IO.userError "silently selected a top in a multi-entity design")
  let trace ← IO.ofExcept (LeanVHDL.trace source (top := "bench"))
  ensure (trace.samples "x" == none) "ambiguous local name selected a port"
  checkBits trace "bench.direct_map.x" [(0, 0), (1, 1)]
  checkBits trace "bench.direct_map.y" [(0, 0), (2, 1)]
  checkBits trace "bench.b" [(0, 0), (2, 1)]
  checkBits trace "bench.c" [(0, 0), (2, 1), (3, 0)]

/-- The shared bench suspends inside a procedure twice per loop iteration.
Its last wake-up advances time one nanosecond past the final signal event. -/
private def timedBench : IO Unit := do
  let trace ← must (Simulation.runFiles Fixtures.bench {entity := "bench"})
  ensure (trace.completion == .quiescent && trace.timeFs == 12000000)
    "procedure did not return to the final indefinite wait at 12 ns"
  let expected := [(0, 0), (1, 1), (3, 0), (5, 1), (7, 0), (9, 1), (11, 0)]
  let samples := expected.map fun (ns, b) =>
    (Simulation.Instant.mk (ns * 1000000) 0, Semantic.Value.enumeration b)
  ensure (trace.history "trigger" == some samples && trace.events.size == 6)
    "transport waveform lost a call or iteration"
  ensure (trace.samples "trigger" == none) "discarded physical time from a timed trace"
  let limits := Simulation.Limits.untilTime (.of 4500 .ps)
  let early ← IO.ofExcept (LeanVHDL.trace Fixtures.benchDesign (limits := limits))
  ensure (early.completion == .timeLimit && early.timeFs == 4500000 &&
    early.events == trace.events.extract 0 2) "incorrect stop between scheduled instants"

/-- A physical time limit includes all deltas of the last clock edge. -/
private def clock : IO Unit := do
  let checked ← elaborate Examples.Clock.source
  let trace ← must (Simulation.run checked {untilFs := some 100000000, maxDeltas := 1})
  ensure (trace.completion == .timeLimit && trace.timeFs == 100000000 && trace.lastDelta == 1)
    "clock stopped before the final delta"
  let samples := (List.range 21).map fun i =>
    (Simulation.Instant.mk (i * 5000000) 0, Semantic.Value.enumeration (i % 2))
  ensure (trace.history "clk" == some samples) "unexpected clock period"
  let mirror := samples.map fun (t, v) => ({t with delta := if t.timeFs == 0 then 0 else 1}, v)
  ensure (trace.history "mirror" == some mirror) "clock copy lost its propagation delta"
  let settled ← IO.ofExcept (Widgets.Waveform.ofTrace trace)
  let expanded ← IO.ofExcept (Widgets.Waveform.ofTrace trace none (some true))
  ensure (settled.ticks.size == 21 && settled.ticks.back!.label == "100 ns" &&
    expanded.ticks.size == 42 && expanded.ticks.back!.label == "100 ns Δ1")
    "physical time and delta views disagree"
  let scaled ← IO.ofExcept (Widgets.Waveform.ofTrace trace (unit := some .us))
  ensure (settled.ticks[0]!.label == "0 ns" && expanded.ticks[0]!.label == "0 ns Δ0" &&
    scaled.ticks[0]!.label == "0 us" && scaled.ticks[1]!.label == "0.005 us" &&
    scaled.ticks.map (·.timeFs) == settled.ticks.map (·.timeFs))
    "display unit changed the time axis or lost precision"
  ensure (trace.elapsed.inUnit .us == 1 / 10 && trace.events[0]!.time.inUnit .ps == 5000)
    "incorrect conversion of trace times"
  let zero ← must (Simulation.run checked (.untilTime 0))
  ensure (zero.completion == .timeLimit && zero.timeFs == 0 && zero.lastDelta == 1)
    "stop at zero skipped initialization deltas"
  discard (rejects .executionLimit (Simulation.run checked {maxSteps := 8}))

set_option linter.style.emptyLine false in
/-- Transport assignments retain earlier updates and replace the projected
suffix. A process resuming at the same time observes the updated signal. -/
private def transactions : IO Unit := do
  let checked ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is signal x, y : bit; begin
      process begin
        x <= transport '1' after 5 ps, '0' after 9 ps, '1' after 11 ps;
        x <= transport '0' after 8 ps;
        wait for 5 ps;
        y <= x;
        wait;
      end process;
    end;
  |])
  let trace ← must (Simulation.run checked)
  ensure (trace.events.map (fun e => (e.timeFs, e.delta)) == #[(5000, 0), (5000, 1), (8000, 0)])
    "transaction replacement or simultaneous timeout ordering failed"
  ensure (trace.timeFs == 8000 && trace.completion == .quiescent)
    "cancelled transaction advanced time"

set_option linter.style.emptyLine false in
/-- An early event cancels the previous timeout. A transport assignment
propagates a short pulse while default inertial delay rejects it. -/
private def pulse : IO Unit := do
  let checked ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is signal x, passed, filtered, seen : bit; begin
      x <= transport '1' after 1 ns, '0' after 2 ns;
      passed <= transport x after 3 ns;
      filtered <= x after 3 ns;
      process begin
        wait on x for 10 ns;
        seen <= x;
        wait;
      end process;
    end;
  |])
  let trace ← must (Simulation.run checked)
  ensure (trace.timeFs == 5000000 && trace.completion == .quiescent)
    "stale timeout advanced physical time"
  let times (name : String) := (trace.history name).map fun samples =>
    samples.map (fun (t, _) => (t.timeFs, t.delta))
  ensure (times "passed" == some [(0, 0), (4000000, 0), (5000000, 0)] &&
    times "filtered" == some [(0, 0)] && times "seen" == some [(0, 0), (1000000, 1)])
    "unexpected pulse propagation or wait sensitivity"

set_option linter.style.emptyLine false in
/-- Loop parameters and value arguments survive a wait. The signal argument
remains a reference to its caller's driver. -/
private def frames : IO Unit := do
  let checked ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x : integer range 0 to 4 := 0;
      procedure emit(signal output : out integer; n : integer) is
      begin
        wait for 1 fs;
        output <= n;
      end procedure;
    begin
      process begin
        for i in 3 downto 1 loop
          emit(x, i);
        end loop;
        wait;
      end process;
    end;
  |])
  let trace ← must (Simulation.run checked)
  ensure (trace.events.map (·.value) == #[.number 3, .number 2, .number 1] &&
    trace.events.map (·.timeFs) == #[1, 2, 3]) "lost loop or call frame across a wait"

set_option linter.style.emptyLine false in
/-- Bound feedback, repeated timeouts, execution without suspension and subtype errors. -/
private def diagnostics : IO Unit := do
  let oscillator ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is signal x : bit; begin x <= not x; end;
  |])
  let error ← rejects .deltaLimit (Simulation.run oscillator {maxDeltas := 7})
  ensure (error.path == "bench.x" && error.message.contains "7") "missing oscillation context"
  let waiting ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is begin process begin wait for 0 ns; end process; end;
  |])
  discard (rejects .deltaLimit (Simulation.run waiting {maxDeltas := 4}))
  let spin ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is begin process begin loop null; end loop; end process; end;
  |])
  discard (rejects .executionLimit (Simulation.run spin {maxStatements := 12}))
  let conditional ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is signal x : bit; begin
      process begin wait until x = '1'; end process;
    end;
  |])
  let waiting ← must (Simulation.run conditional)
  ensure (waiting.completion == .quiescent && waiting.events.isEmpty)
    "a conditional wait without events must stay suspended"
  let overflow ← elaborate ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x : integer range 0 to 1 := 0;
    begin
      x <= x + 1;
    end;
  |])
  discard (rejects .typeMismatch (Simulation.run overflow))

/-- Run all simulation regressions without an external simulator. -/
def run : IO Unit := do
  chain
  display
  simultaneous
  sequential
  hierarchy
  timedBench
  clock
  transactions
  pulse
  frames
  diagnostics
  IO.println "Simulation tests passed for timed signals, delta cycles, waits, loops and procedures."

end LeanVHDLTest.SimulationTests
