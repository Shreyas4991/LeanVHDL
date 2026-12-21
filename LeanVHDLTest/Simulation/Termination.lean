/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Verification.Finish
import LeanVHDLTest.Examples.LeanFiles.Verification.Stop

/-!
# Explicit termination of timed VHDL simulations

These checks exercise both overloads of STD.ENV.STOP and STD.ENV.FINISH.
The simulator returns the final trace to Lean, including the status and
call site. A second simulation in the same process starts independently.
-/

namespace LeanVHDLTest.TerminationTests

open LeanVHDL LeanVHDL.ResolvedCore LeanVHDL.Simulation LeanVHDL.Widgets
open Examples.Verification

/-- Fail the suite with the property that was violated. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- STOP inside a suspended call preempts the caller and future response.
A later step must be inert even while a driver has pending transactions. -/
private def nestedStop : IO Unit := do
  let checked ← IO.ofExcept ((Semantic.Concurrent.elaborateFiles
    [{name := "timeout", tree := Stop.source}] {entity := "bench"}).mapError reprStr)
  let initial ← IO.ofExcept ((Simulation.start checked).mapError reprStr)
  let stopped ← IO.ofExcept ((Simulation.step initial).mapError reprStr)
  let again ← IO.ofExcept ((Simulation.step stopped).mapError reprStr)
  let .stopped request := stopped.trace.completion | throw (IO.userError "expected STOP")
  ensure (request.status == some 7 && request.instant == ⟨3000000, 0⟩ &&
    request.path == "bench.controller" && request.origin.span.isSome) "lost nested STOP context"
  let [warning] := stopped.trace.messages.toList | throw (IO.userError "caller continued")
  ensure (warning.process == request.process && warning.text == "Response timed out" &&
    !stopped.trace.hasErrors && stopped.trace.events.isEmpty) "lost report or applied late response"
  ensure (stopped.nextTime?.isNone && !stopped.quiescent && !stopped.pending.isEmpty &&
    again.trace == stopped.trace) "a stopped state advanced to a queued transaction"

/-- Finishing at a time limit retains the update at that delta. The call
site belongs to the testbench even when the signal view is filtered. -/
private def clockedFinish : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace Finish.source (limits := .untilTime (.of 25 .ns)))
  let .finished request := trace.completion | throw (IO.userError "expected FINISH")
  ensure (request.status == some 0 && request.instant == ⟨25000000, 1⟩ &&
    trace.timeFs == 25000000 && trace.lastDelta == 1) "lost explicit zero or final instant"
  ensure ((trace.history "count").bind List.getLast? == some (request.instant, .number 3) &&
    trace.messages.map (·.text) == #["Checked 3 rising edges"]) "lost the final signal or report"
  let doc := SourceDocument.ofTree Finish.source "file:///Finish.lean" ⟨3, 0⟩
  let view ← IO.ofExcept (Waveform.ofTrace trace (some "clk") (doc := some doc))
  ensure (view.status == "std.env.finish(0)" && view.toText.contains "25 ns Δ1" &&
    view.exitSite.any (fun site => site.location.any (·.uri == doc.uri)))
    "the waveform lost the FINISH call site"
  let early ← IO.ofExcept (LeanVHDL.trace Finish.source (limits := .untilTime (.of 24 .ns)))
  ensure (early.completion == .timeLimit && early.messages.isEmpty)
    "FINISH ran beyond the observation window"

set_option linter.style.emptyLine false in
/-- A parameterless call during initialization prevents other activations.
A signal-free design still has a visible terminal status. -/
private def initialization : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
    begin
      first : process begin
        std.env.stop;
        report "unreachable";
        wait;
      end process;
      later : process begin
        report "later activation";
        wait;
      end process;
    end architecture;
  |]))
  let .stopped request := trace.completion | throw (IO.userError "missing initialization STOP")
  let view ← IO.ofExcept (Waveform.ofTrace trace)
  ensure (request.status.isNone && request.instant == ⟨0, 0⟩ && trace.messages.isEmpty &&
    view.toText.contains "bench.first  std.env.stop" && !view.toText.contains "stop(0)")
    "omitted status collapsed to zero or initialization continued"

set_option linter.style.emptyLine false in
/-- A postponed FINISH executes at the settled delta after signal propagation. -/
private def postponed : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    use std.env.finish;

    entity bench is
    end entity;

    architecture sim of bench is
      signal a, b : bit;
    begin
      a <= '1' after 1 ns, '0' after 2 ns;
      b <= a;
      observer : postponed process begin
        wait on a;
        finish;
        wait;
      end process;
    end architecture;
  |]))
  let .finished request := trace.completion | throw (IO.userError "missing postponed FINISH")
  ensure (request.status.isNone && request.instant == ⟨1000000, 1⟩ &&
    (trace.history "b").bind List.getLast? == some (request.instant, .enumeration 1))
    "postponed FINISH ran before settlement"

set_option linter.style.emptyLine false in
/-- Evaluate a signed status exactly once, in the calling frame. A local
procedure with the same spelling must still execute its ordinary body. -/
private def resolution : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    use std.env.all;

    entity bench is
    end entity;

    architecture sim of bench is
      signal value : integer := 0;
      procedure stop is
      begin
        report "local stop";
      end procedure;
      function status_of(n : integer) return integer is
      begin
        report "status evaluated";
        return -n;
      end function;
    begin
      value <= 3 after 1 ns;
      monitor : process(all) begin
        if value > 0 then
          stop;
          std.env.finish(status => status_of(value));
        end if;
      end process;
    end architecture;
  |]) (limits := {stopSeverity := none}))
  let .finished request := trace.completion | throw (IO.userError "incorrect overload")
  ensure (request.status == some (-3) && request.instant == ⟨1000000, 0⟩ &&
    trace.messages.map (·.text) == #["local stop", "status evaluated"])
    "wrong procedure identity or status evaluation"

set_option linter.style.emptyLine false in
/-- An invalid status is a diagnostic. The same Lean process can immediately
run a new simulation, even after earlier STOP and FINISH requests. -/
private def isolation : IO Unit := do
  let invalid := LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal n : integer := 2147483647;
    begin
      process begin
        std.env.stop(n + 1);
        wait;
      end process;
    end architecture;
  |])
  let .error diagnostic := invalid | throw (IO.userError "accepted out-of-range status")
  ensure (diagnostic.contains "subtype") "missing status constraint diagnostic"
  let next ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
    begin
      process begin
        wait for 1 ns;
        report "still running";
        wait;
      end process;
    end architecture;
  |]))
  ensure (next.completion == .quiescent && next.timeFs == 1000000 &&
    next.messages.map (·.text) == #["still running"]) "termination leaked into the next run"

/-- Run the termination and isolation checks in one Lean process. -/
def run : IO Unit := do
  nestedStop
  clockedFinish
  initialization
  postponed
  resolution
  isolation
  IO.println "Termination tests passed for STD.ENV calls, final traces and independent runs."

end LeanVHDLTest.TerminationTests
