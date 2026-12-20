/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDLTest.Examples.LeanFiles.DeltaChain

/-!
# Delta-cycle simulation tests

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

/-- The terminal and Infoview use the same labels and effective values.
A process ending in a wait on a signal resumes when that signal changes. -/
private def display : IO Unit := do
  let source := [vhdl|
    entity bench is end;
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

/-- The order of concurrent statements must not expose a partially updated net. -/
private def simultaneous : IO Unit := do
  let checked ← elaborate ([vhdl|
    entity bench is end;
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

/-- Consecutive writes replace the pending transaction. A signal read by the
same process still returns its previous value until the next delta. -/
private def sequential : IO Unit := do
  let checked ← elaborate ([vhdl|
    entity bench is end;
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
    entity bench is end;
    architecture sim of bench is signal x : bit; begin x <= x; end;
  |])
  let quiet ← must (Simulation.run stable {maxDeltas := 1})
  ensure (quiet.lastDelta == 1 && quiet.events.isEmpty) "unchanged signal emitted an event"

/-- A direct port connection adds no delta. A dynamic input expression has its
own implicit assignment and evaluates in the enclosing architecture. -/
private def hierarchy : IO Unit := do
  let source := [vhdl|
    entity leaf is port (x : in bit; y : out bit); end;
    architecture rtl of leaf is begin y <= x; end;
    entity bench is end;
    architecture sim of bench is
      signal a, b, c : bit;
    begin
      a <= '1';
      direct_map : entity work.leaf port map (a, b);
      expression_map : entity work.leaf port map (not a, c);
    end;
  |]
  let .error _ := LeanVHDL.trace source
    | throw (IO.userError "silently selected a top in a multi-entity design")
  let trace ← IO.ofExcept (LeanVHDL.trace source (top := "bench"))
  ensure (trace.samples "x" == none) "ambiguous local name selected a port"
  checkBits trace "bench.direct_map.x" [(0, 0), (1, 1)]
  checkBits trace "bench.direct_map.y" [(0, 0), (2, 1)]
  checkBits trace "bench.b" [(0, 0), (2, 1)]
  checkBits trace "bench.c" [(0, 0), (2, 1), (3, 0)]

/-- Check bounded feedback, unsupported timing and run-time subtype constraints. -/
private def diagnostics : IO Unit := do
  let oscillator ← elaborate ([vhdl|
    entity bench is end;
    architecture sim of bench is signal x : bit; begin x <= not x; end;
  |])
  let error ← rejects .deltaLimit (Simulation.run oscillator {maxDeltas := 7})
  ensure (error.path == "bench.x" && error.message.contains "7") "missing oscillation context"
  let delayed ← elaborate ([vhdl|
    entity bench is end;
    architecture sim of bench is signal x : bit; begin x <= '1' after 1 ns; end;
  |])
  discard (rejects .unsupported (Simulation.run delayed))
  let waiting ← elaborate ([vhdl|
    entity bench is end;
    architecture sim of bench is begin process begin wait for 1 ns; end process; end;
  |])
  discard (rejects .unsupported (Simulation.run waiting))
  let overflow ← elaborate ([vhdl|
    entity bench is end;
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
  diagnostics
  IO.println "Simulation tests passed for zero-delay signals, processes, ports and delta limits."

end LeanVHDLTest.SimulationTests
