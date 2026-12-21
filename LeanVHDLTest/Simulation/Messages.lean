/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Verification.AndGate
import LeanVHDLTest.Examples.LeanFiles.Verification.Sampling

/-!
# Regression tests for simulation messages

The tests observe reports and failed assertions at exact instants, including
events inside calls, wait predicates and postponed processes. They also check
source navigation, severity cutoffs and the terminal view of a signal-free design.
-/

namespace LeanVHDLTest.MessageTests

open LeanVHDL LeanVHDL.Simulation LeanVHDL.Widgets LeanVHDL.ResolvedCore
open Examples.Verification

/-- Fail the suite on an unexpected diagnostic or scheduling outcome. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Successful assertions produce no output. An imported procedure reports
its own statement site while retaining the caller's process identity. -/
private def examples : IO Unit := do
  let gate ← IO.ofExcept (LeanVHDL.trace AndGate.source)
  ensure (!gate.hasErrors && gate.completion == .quiescent &&
    gate.messages.map (·.text) == #["Checking the AND gate", "Checks complete"])
    "a successful assertion produced a message or the gate did not finish"
  let trace ← IO.ofExcept (LeanVHDL.trace Sampling.bench (imports := [Sampling.checks]))
  let [early, settled] := trace.messages.toList | throw (IO.userError "expected two samples")
  ensure (early.path == "bench.checker" && early.process == settled.process &&
    early.instant == ⟨2000000, 0⟩ && settled.instant == ⟨2000000, 1⟩ &&
    early.origin.source == 0 && settled.origin.source == 1) "lost source or execution context"
  ensure (early.kind == .assertion && early.severity == .warning &&
    early.text == "Early sample was '0'" && settled.kind == .report &&
    settled.severity == .note && settled.text == "Second sample was '1'" && !trace.hasErrors)
    "wrong message kind, severity or evaluated text"
  let checks := SourceDocument.ofTree Sampling.checks "file:///Checks.lean" ⟨10, 4⟩
  let bench := SourceDocument.ofTree Sampling.bench "file:///Bench.lean" ⟨20, 1⟩
  let wave ← IO.ofExcept (Waveform.ofTrace trace (some "y") (doc := some bench)
    (imports := #[some checks]) (interactive := true))
  let .ok decoded := Lean.fromJson? (α := Waveform) (Lean.toJson wave)
    | throw (IO.userError "waveform messages did not round-trip")
  let [first, second] := decoded.messages.toList | throw (IO.userError "messages lost in widget")
  ensure (first.location.any (·.uri == checks.uri) && second.location.any (·.uri == bench.uri) &&
    decoded.toText.contains "2 ns Δ0  [warning]" && decoded.toText.contains "2 ns Δ1  [note]")
    "collapsed waveforms must preserve both source sites and delta indices"

set_option linter.style.emptyLine false in
/-- Exercise the default assertion message, explicit severity and a function
whose report would expose evaluation of a successful assertion's operands. -/
private def defaults : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      function noisy return severity_level is
      begin
        report "unexpected severity evaluation";
        return failure;
      end function;
    begin
      checker : process
        variable n : integer := 0;
      begin
        assert true report integer'image(10 / n) severity noisy;
        assert false;
        report "a ""quote""";
        assert false severity note;
        report "n=" & integer'image(n) severity warning;
        wait;
      end process;
    end architecture;
  |]))
  ensure (trace.messages.map (·.severity) == #[.error, .note, .note, .warning] &&
    trace.messages.map (·.text) ==
      #["Assertion violation", "a \"quote\"", "Assertion violation", "n=0"] &&
    trace.hasErrors && trace.completion == .quiescent) "wrong defaults or eager report expression"
  let view ← IO.ofExcept (Waveform.ofTrace trace)
  ensure (view.rows.isEmpty && view.toText.contains "[error] bench.checker" &&
    view.toText.contains "n=0") "signal-free messages were hidden"

set_option linter.style.emptyLine false in
/-- A stop inside a function unwinds the caller and preserves prior reports.
A subsequent step cannot run the pending transaction or a later process. -/
private def stopping : IO Unit := do
  let source := [vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal clk : bit;
      function checked(x : bit) return bit is
      begin
        assert x = '1' report "bad input" severity failure;
        return x;
      end function;
    begin
      clk <= '1' after 5 ns;
      worker : process
        variable result : bit;
      begin
        wait for 2 ns;
        report "enter";
        result := checked(clk);
        report "returned";
        wait;
      end process;
      other : process begin
        wait for 2 ns;
        report "later process";
        wait;
      end process;
    end architecture;
  |]
  let checked ← IO.ofExcept ((Semantic.Concurrent.elaborateFiles
    [{name := "bench", tree := source}] {entity := "bench"}).mapError reprStr)
  let initial ← IO.ofExcept ((Simulation.start checked).mapError reprStr)
  let stopped ← IO.ofExcept ((Simulation.step initial).mapError reprStr)
  let again ← IO.ofExcept ((Simulation.step stopped).mapError reprStr)
  ensure (stopped.trace.completion == .severityLimit && stopped.trace.hasErrors &&
    !stopped.quiescent && stopped.trace.timeFs == 2000000 &&
    stopped.trace.messages.map (·.text) == #["enter", "bad input"] &&
    again.trace == stopped.trace) "a nested failure did not stop immediately"
  let all ← IO.ofExcept (LeanVHDL.trace source (limits := {stopSeverity := none}))
  ensure (all.completion == .quiescent && all.timeFs == 5000000 && all.hasErrors &&
    all.messages.map (·.text) == #["enter", "bad input", "returned", "later process"])
    "disabled cutoff lost messages or suppressed later work"
  let strict ← IO.ofExcept (LeanVHDL.trace source (limits := {stopSeverity := some .note}))
  ensure (strict.completion == .severityLimit && !strict.hasErrors &&
    strict.messages.map (·.text) == #["enter"]) "report did not honor configured threshold"

set_option linter.style.emptyLine false in
/-- A report can stop initialization before any signal exists. Dynamic
message expressions are evaluated using VHDL scalar representations. -/
private def initialStop : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
    begin
      driver : process
      begin
        report boolean'image(false) & " at " & time'image(2 ns) severity error;
        report "unreachable";
        wait;
      end process;
    end architecture;
  |]) (limits := {stopSeverity := some .error}))
  let [entry] := trace.messages.toList | throw (IO.userError "expected one report")
  ensure (trace.completion == .severityLimit && trace.hasErrors &&
    entry.kind == .report && entry.severity == .error && entry.instant == ⟨0, 0⟩ &&
    entry.text == "false at 2000000 fs") "report failed to stop at initialization"

set_option linter.style.emptyLine false in
/-- A wait predicate may report on an event even when the process stays
asleep. The postponed assertion observes the final delta after the copy. -/
private def observers : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal clk, copy : bit;
      function low(x : bit) return boolean is
      begin
        report "test " & bit'image(x);
        return x = '0';
      end function;
    begin
      clk <= '1' after 2 ns, '0' after 4 ns;
      copy <= clk;
      high : assert clk = '0' report "high" severity warning;
      watcher : process begin
        wait until low(clk);
        report "awake";
        wait;
      end process;
      settled : postponed process(clk) begin
        assert copy = '0' report "copied" severity warning;
      end process;
    end architecture;
  |]))
  let actual := trace.messages.toList.map fun m =>
    (m.instant.timeFs, m.instant.delta, m.path, m.text)
  ensure (actual == [(2000000, 0, "bench.high", "high"),
    (2000000, 0, "bench.watcher", "test '1'"), (2000000, 1, "bench.settled", "copied"),
    (4000000, 0, "bench.watcher", "test '0'"), (4000000, 0, "bench.watcher", "awake")])
    s!"unexpected observer order {repr actual}"

set_option linter.style.emptyLine false in
/-- A process sensitive to all reads observes signals used only by the
message or severity. Concurrent assertions wake on their conditions. -/
private def sensitivity : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal n : integer := 0;
      signal level : severity_level := note;
    begin
      n <= 1 after 1 ns;
      level <= warning after 2 ns;
      check_once : assert false report integer'image(n) severity warning;
      monitor : process(all) begin
        report integer'image(n) severity level;
      end process;
    end architecture;
  |]))
  ensure (trace.messages.map (·.text) == #["0", "0", "1", "1"] &&
    trace.messages.map (·.severity) == #[.warning, .note, .note, .warning])
    "incorrect sensitivity to report operands"

/-- Run the self-checking examples and the scheduler and presentation regressions. -/
def run : IO Unit := do
  examples
  defaults
  stopping
  initialStop
  observers
  sensitivity
  IO.println "Simulation message tests passed for assertions, reports, source sites and stopping."

end LeanVHDLTest.MessageTests
