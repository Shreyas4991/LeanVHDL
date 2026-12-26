/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.CircuitIR.Verilog
import LeanVHDLTest.Examples.LeanFiles.Clock
import LeanVHDLTest.Examples.LeanFiles.DeltaChain
import LeanVHDLTest.Examples.LeanFiles.Verification.Finish
import LeanVHDLTest.Examples.LeanFiles.Verification.Sampling
import LeanVHDLTest.Examples.LeanFiles.Verification.Scoreboard
import LeanVHDLTest.Examples.LeanFiles.Verification.Stop
import LeanVHDLTest.Examples.LeanFiles.Verification.TextIO

/-!
# Headless simulation and synthesis regression tests

These tests run the compiled LeanVHDL executable and inspect its output and
process status. The clocked counter runs three ways, as an embedded design,
as an included file and as an external file. Additional runs exercise failure
reporting, file order, severity policy and protection of existing files.
-/

namespace LeanVHDLTest.CommandLineTests

open LeanVHDL LeanVHDL.Simulation Examples.Verification System

/-- External counterpart of the embedded three-edge counter. -/
#include_vhdl "../Examples/VHDLfiles/finish.vhdl" as counter

/-- State the property that failed, including the actual CLI output on status errors. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- The CLI is a sibling of the native test driver. Also allow running the
suite directly from Lean at the project root after `lake build`. -/
private def executable : IO FilePath := do
  let sibling := ((← IO.appPath).withFileName "leanvhdl").withExtension FilePath.exeExtension
  if ← sibling.pathExists then return sibling
  return (FilePath.mk ".lake/build/bin/leanvhdl").withExtension FilePath.exeExtension

/-- Capture both streams separately. No shell is involved, including for paths with spaces. -/
private def invoke (args : Array String) (status : UInt32) : IO IO.Process.Output := do
  let result ← IO.Process.output {cmd := (← executable).toString, args}
  ensure (result.exitCode == status)
    s!"{args} returned {result.exitCode}, expected {status}\n{result.stdout}\n{result.stderr}"
  return result

/-- The two sources have different indentation and file headers. Ignore only
their byte spans when comparing the embedded and included traces. -/
private def withoutSpans (trace : Trace) : Trace :=
  let completion := match trace.completion with
    | .finished call => Completion.finished {call with origin.span := none}
    | other => other
  {trace with
    signals := trace.signals.map fun s => {s with origin.span := none}
    messages := trace.messages.map fun m => {m with origin.span := none}
    completion}

/-- Check every event and message across all three entry points. The two
file-based paths must agree byte for byte, including the source spans. -/
private def counterRun (dir : FilePath) : IO Unit := do
  let embedded ← IO.ofExcept (LeanVHDL.trace Finish.source)
  let included ← IO.ofExcept (LeanVHDL.trace counter)
  ensure (withoutSpans embedded == withoutSpans included)
    "the embedded and included counters produced different traces"
  let file := dir / "clocked counter.vhdl"
  let vcd := dir / "counter.vcd"
  let json := dir / "counter.json"
  IO.FS.writeFile file counter.source
  let usage ← invoke #["simulate", "--json", "-", file.toString] 2
  ensure (usage.stderr.contains "top entity") "a flag was accepted as the top"
  let result ← invoke #["simulate", "bench", "--vcd", vcd.toString, file.toString,
    "--json", json.toString] 0
  ensure (result.stderr.isEmpty && result.stdout.contains "25 ns Δ1" &&
    result.stdout.contains "std.env.finish(0)" && result.stdout.contains "clocked counter.vhdl:")
    "missing terminal completion, source location or delta"
  ensure ((← IO.FS.readFile json) == included.jsonText &&
    (← IO.FS.readFile vcd) == (← IO.ofExcept included.toVcd))
    "CLI export differs from the included run"
  let early ← IO.ofExcept (LeanVHDL.trace counter (limits := .untilTime (.of 12500 .ps)))
  let partialRun ← invoke #["simulate", "bench", file.toString, "--until", "12.5ns",
    "--json", "-"] 0
  ensure (early.completion == .timeLimit && partialRun.stdout == early.jsonText)
    "fractional stop time or streamed JSON changed the observation window"
  let limited ← invoke #["simulate", "bench", file.toString, "--max-statements", "1"] 3
  ensure (limited.stderr.contains "instruction limit") "ignored per-activation instruction budget"
  let edge ← invoke #["simulate", "bench", "--until", "25ns", "--vcd", "-", file.toString] 0
  ensure (edge.stdout == (← IO.ofExcept embedded.toVcd)) "lost the final delta at the bound"
  let collision ← invoke #["simulate", "bench", file.toString, "--json", file.toString] 4
  ensure (collision.stderr.contains "output:" && (← IO.FS.readFile file) == counter.source)
    "CLI overwrote its input"

/-- Input order determines package visibility. Warnings fail the run only
when explicitly selected as the stopping threshold. -/
private def packageRun (dir : FilePath) : IO Unit := do
  let pkg := dir / "checks.vhd"
  let bench := dir / "sampling.vhdl"
  IO.FS.writeFile pkg Sampling.checks.source
  IO.FS.writeFile bench Sampling.bench.source
  let args := #["simulate", "bench", pkg.toString, bench.toString]
  let normal ← invoke args 0
  ensure (normal.stdout.contains "checks.vhd:" && normal.stdout.contains "sampling.vhdl:" &&
    normal.stdout.contains "Second sample") "lost package and caller locations"
  let strict ← invoke (args ++ #["--stop-severity", "warning"]) 1
  ensure (strict.stdout.contains "Stopped on severity" && !strict.stdout.contains "Second sample")
    "warning threshold failed to end the run"
  let missing ← invoke #["simulate", "bench", bench.toString] 3
  ensure (missing.stderr.contains "analysis:" && missing.stdout.isEmpty)
    "missing package produced no analysis diagnostic"

/-- WORK follows each file's library. An explicit top may select an earlier
group, and importing from another library requires the right logical name. -/
private def libraries (dir : FilePath) : IO Unit := do
  let pkg := dir / "observations.vhdl"
  let bench := dir / "sample.vhdl"
  IO.FS.writeFile pkg Sampling.checks.source
  IO.FS.writeFile bench Sampling.bench.source
  let localRun ← invoke #["simulate", "bench", "--work=Checks", pkg.toString, bench.toString] 0
  ensure (localRun.stdout.contains "Second sample") "WORK did not follow the source library"
  IO.FS.writeFile bench (Sampling.bench.source.replace "use work." "library checks; use checks.")
  let files := #["--work", "Checks", pkg.toString, "--work=work", bench.toString]
  let imported ← invoke (#["simulate", "work.bench"] ++ files) 0
  ensure (imported.stdout == localRun.stdout) "library selection changed the testbench trace"
  let missing ← invoke #["simulate", "bench", pkg.toString, bench.toString] 3
  ensure (missing.stderr.contains "unknown logical library") "library clause found an unrelated package"

/-- The copy adds one delta per edge, plus the initial assignment at time zero.
The run through 30 microseconds therefore needs exactly 12,001 steps. -/
private def budgets (dir : FilePath) : IO Unit := do
  let file := dir / "clock.vhdl"
  IO.FS.writeFile file Examples.Clock.source.source
  let args := #["simulate", "bench", file.toString, "--until", "30us"]
  let capped ← invoke args 3
  ensure (capped.stderr.contains "step limit 10000" && capped.stderr.contains "--max-steps")
    "the default limit or advice for a bounded run changed"
  discard (invoke (args ++ #["--max-steps", "12000"]) 3)
  let complete ← invoke (args ++ #["--max-steps", "12001", "--vcd", "-"]) 0
  ensure (complete.stdout.endsWith "#30000000000\n0s0\n0s1\n") "lost the final settled update"
  IO.FS.writeFile file Examples.DeltaChain.source.source
  let chain := #["simulate", "bench", file.toString, "--max-deltas"]
  let stopped ← invoke (chain.push "2") 3
  ensure (stopped.stderr.contains "delta limit 2") "the delta limit did not apply at time zero"
  discard (invoke (chain.push "3") 0)

/-- The CLI splits records at line endings. Captured VHDL output belongs
inside JSON even when the user requests JSON on standard output. -/
private def textInput (dir : FilePath) : IO Unit := do
  let file := dir / "accumulator.vhdl"
  let input := dir / "samples.txt"
  IO.FS.writeFile file Examples.TextIO.source.source
  IO.FS.writeFile input "12\r\n\r\n-5"
  let args := #["simulate", "accumulator", "--input", input.toString, file.toString]
  let result ← invoke (args ++ #["--json", "-"]) 0
  let expected ← IO.ofExcept (LeanVHDL.trace Examples.TextIO.source
    (limits := {inputLines := ["12", "", "-5"]}))
  ensure (result.stdout == expected.jsonText && result.stderr.isEmpty)
    "TEXTIO output escaped JSON or input records changed"
  let table ← invoke args 0
  ensure (table.stdout.contains "sum =   12\nskipped \nsum =    7") "missing TEXTIO output"

/-- VHDL opens simulation names. Only paths provided on the command line
are read or created, and an export cannot overwrite its input. -/
private def namedFiles (dir : FilePath) : IO Unit := do
  let file := dir / "scoreboard.vhdl"
  let samples := dir / "data.txt"
  let totals := dir / "results.txt"
  IO.FS.writeFile file Examples.Scoreboard.source.source
  IO.FS.writeFile samples "4\n-1\n5\n"
  let args := #["simulate", "bench", file.toString, "--read-file", s!"samples.txt={samples}",
    "--write-file", s!"totals.txt={totals}", "--json", "-"]
  let result ← invoke args 0
  let expected ← IO.ofExcept (LeanVHDL.trace Examples.Scoreboard.source
    (limits := {files := Examples.Scoreboard.samples}))
  ensure (result.stdout == expected.jsonText) "named file trace differs from Lean"
  ensure ((← IO.FS.readFile totals) == "4\n3\n8\n") "wrong named TEXT output"
  discard (invoke args 4)

/-- Continuing after a failure must never allow a later successful FINISH
to turn the run green. An explicit nonzero status reaches the shell. -/
private def failures (dir : FilePath) : IO Unit := do
  let failing := [vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
    begin
      process begin
        assert false report "wrong count" severity failure;
        std.env.finish(0);
        wait;
      end process;
    end architecture;
  |]
  let file := dir / "outcome.vhdl"
  let args := #["simulate", "bench", file.toString]
  IO.FS.writeFile file failing.source
  let failed ← invoke args 1
  ensure (failed.stdout.contains "[failure]" && failed.stdout.contains "wrong count" &&
    failed.stdout.contains "Stopped on severity") "assertion diagnostic missing"
  let result ← invoke (args ++ #["--stop-severity", "none", "--json", "-"]) 1
  let expected ← IO.ofExcept (LeanVHDL.trace failing (limits := {stopSeverity := none}))
  ensure (result.stdout == expected.jsonText && expected.completion.exitRequest?.isSome)
    "lost the failed check or subsequent FINISH"
  IO.FS.writeFile file Stop.source.source
  let stop ← invoke args 7
  ensure (stop.stdout.contains "std.env.stop(7)") "lost explicit status"
  for code in ["-1", "256"] do
    IO.FS.writeFile file (Stop.source.source.replace "await_response(7)" s!"await_response({code})")
    let bounded ← invoke args 1
    ensure (bounded.stdout.contains s!"std.env.stop({code})") "nonportable status lost"

/-- Rejected designs produce diagnostics on stderr and no export files. -/
private def rejection (dir : FilePath) : IO Unit := do
  let strings := [vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal text : string(1 to 3) := "abc";
    begin
    end architecture;
  |]
  let stringsFile := dir / "strings.vhdl"
  IO.FS.writeFile stringsFile strings.source
  let text ← invoke #["simulate", "bench", stringsFile.toString] 0
  ensure (text.stdout.contains "bench.text(1)" && text.stdout.contains "bench.text(3)")
    "missing string waveform rows"
  let invalid := [vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal value : integer range 0 to 1;
      signal requested : integer := 2;
    begin
      process
      begin
        value <= force requested;
        wait;
      end process;
    end architecture;
  |]
  let file := dir / "invalid-force.vhdl"
  let output := dir / "rejected.json"
  IO.FS.writeFile file invalid.source
  let args := #["simulate", "bench", file.toString, "--json", output.toString]
  let rejected ← invoke args 3
  ensure (rejected.stdout.isEmpty && rejected.stderr.contains "simulation:" &&
    rejected.stderr.contains "violates its declared subtype" &&
    rejected.stderr.contains "invalid-force.vhdl:" && !(← output.pathExists))
    "invalid force produced an artifact or lost its diagnostic"
  let wrongTop ← invoke #["simulate", "missing", file.toString] 3
  ensure (wrongTop.stderr.contains "elaboration:") "missing top has no elaboration diagnostic"
  IO.FS.writeFile file "entity"
  let malformed ← invoke args 3
  ensure (malformed.stderr.contains "input:" && malformed.stderr.contains "invalid-force.vhdl:")
    "malformed design has no parse diagnostic"
  for flags in #[#["--strict-bounds", "--strict-bounds"], #["--max-statements", "0"], #["--max-statements", "abc"],
      #["--max-steps", "0"], #["--max-steps", "1", "--max-steps", "2"],
      #["--max-deltas", "-1"], #["--max-steps"], #["--max-steps", "1ms"],
      #["--work"], #["--work=foo.bar"], #["--work", "bad__name", "extra.vhdl"],
      #["--work=lib", "--work", "work", "extra.vhdl"],
      #["--until", "0.1fs"], #["--until", "1ns", "--until", "2ns"],
      #["--stop-severity", "bad"], #["--invalid"], #["--vcd", "-", "--json", "-"],
      #["--json"]] do
    let bad ← invoke (#["simulate", "bench", file.toString] ++ flags) 2
    ensure (bad.stderr.contains "usage:" && bad.stdout.isEmpty) "expected usage on stderr"

/-- A dead branch distinguishes optional early bounds diagnostics from
checks required when the statement actually executes. -/
private def boundsPolicy (dir : FilePath) : IO Unit := do
  let file := dir / "bounds.vhdl"
  IO.FS.writeFile file "entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable bits : bit_vector(1 to 3);
  begin
    if false then
      bits(4) := '0';
    end if;
    wait;
  end process;
end architecture;"
  let args := #["simulate", "bench", file.toString]
  discard (invoke args 0)
  let result ← invoke (args.push "--strict-bounds") 3
  ensure (result.stderr.contains "analysis:" && result.stderr.contains "array index outside")
    "strict bounds diagnostics lost their phase or cause"

/-- The CLI and Lean accept the same top-level association list. Type
binding must precede the value generic that depends on it. -/
private def topGenerics (dir : FilePath) : IO Unit := do
  let source := [vhdl|
    entity seeded is
      generic (type t; seed : t; width : positive := 1);
    end entity;

    architecture sim of seeded is
      signal value : t := seed;
    begin
      process
      begin
        assert value = seed and width = 3 severity failure;
        report "completed";
        wait;
      end process;
    end architecture;
  |]
  let path := dir / "seeded.vhdl"
  IO.FS.writeFile path source.source
  let map := "t => bit, seed => '1', width => 3"
  let expected ← IO.ofExcept (LeanVHDL.trace source (genericMap := some map))
  ensure (expected.signals.all (fun signal => signal.type.owner.isNone))
    "the top entity acquired ownership of a STANDARD type"
  ensure (!expected.hasErrors && expected.messages.map (·.text) == #["completed"])
    "wrong result in generic root"
  let args := #["simulate", "seeded", path.toString, "--generic-map"]
  let actual ← invoke (args ++ #[map, "--json", "-"]) 0
  ensure (actual.stdout == expected.jsonText) "top-level generic binding differs between Lean and CLI"
  let named ← invoke #["simulate", "RTL.seeded", "--work=rtl", path.toString,
    "--generic-map", map, "--json", "-"] 0
  ensure (named.stdout == expected.jsonText) "top-level generic binding ignored the library"
  for actuals in ["t => bit_vector(4 downto 2), seed => \"101\", width => 3",
      "t => integer range 2 to 7, seed => 6, width => 3"] do
    let trace ← IO.ofExcept (LeanVHDL.trace source (genericMap := some actuals))
    let cli ← invoke (args ++ #[actuals, "--json", "-"]) 0
    ensure (!trace.hasErrors && cli.stdout == trace.jsonText) "constrained root map changed in the CLI"
  let invalid ← invoke (args.push "integer range 2 to 7, 9, 3") 3
  ensure (invalid.stderr.contains "violates its result subtype") "out-of-range generic seed accepted"
  let bad ← invoke (args.push "bit, '1', 3) garbage") 3
  ensure (bad.stderr.contains "invalid top generic map") "trailing generic map input was ignored"

/-- Check instance selection across two source files. A bad selection
must fail before the CLI creates the requested output file. -/
private def hierarchy (args : Array String) (output : FilePath) : IO Unit := do
  let full ← invoke (args.push "--hierarchical") 0
  ensure (full.stdout.contains "module leaf (" && full.stdout.contains "leaf u (")
    "missing child module or instance label"
  let mixed ← invoke (args ++ #["--flatten", "PARENT.U"]) 0
  ensure (mixed.stdout.contains "module parent (" && !mixed.stdout.contains "module leaf (")
    "selected child was not inlined"
  discard (invoke (args.push "--flatten") 2)
  discard (invoke (args.push "--dont-touch") 2)
  let kept ← invoke (args ++ #["--dont-touch", "u", "--optimize"]) 0
  ensure (kept.stdout.contains "keep_hierarchy" && kept.stdout.contains "leaf u (")
    "default flattening lost a protected instance"
  let conflict ← invoke (args ++ #["--dont-touch", "u", "--flatten", "parent.u", "-o", output.toString]) 3
  ensure (conflict.stderr.contains "protected" && !(← output.pathExists))
    "conflicting constraints silently discarded a boundary"
  discard (invoke (args ++ #["--dont-touch", "absent"]) 3)
  let bad ← invoke (args ++ #["--flatten", "absent", "-o", output.toString]) 3
  ensure (bad.stdout.isEmpty && bad.stderr.contains "absent" && !(← output.pathExists))
    "failed selection wrote a module or lost its diagnostic"

/-- Compare synthesis through the command line and embedded source. The CLI
must preserve both existing output files and input files passed by mistake. -/
private def synthesis (dir : FilePath) : IO Unit := do
  let leaf := dir / "cell.vhdl"
  let parent := dir / "parent design.vhdl"
  let output := dir / "parent netlist.v"
  IO.FS.writeFile leaf Verilog.leaf.source
  IO.FS.writeFile parent Verilog.parent.source
  let actuals := "n => 2"
  let expected ← IO.ofExcept (synthesize Verilog.parent (imports := [Verilog.leaf])
    (genericMap := actuals))
  let args := #["synth", "parent", leaf.toString, parent.toString, "--generic-map", actuals]
  hierarchy args output
  let streamed ← invoke args 0
  ensure (streamed.stdout == expected && streamed.stderr.isEmpty) "incorrect synthesis stdout"
  let exported ← invoke (args ++ #["-o", output.toString]) 0
  ensure (exported.stdout.isEmpty && (← IO.FS.readFile output) == expected)
    "CLI and Lean produced different Verilog"
  discard (invoke (args ++ #["--output", parent.toString]) 4)
  ensure ((← IO.FS.readFile parent) == Verilog.parent.source) "overwrote a VHDL input"
  discard (invoke (args ++ #["-o", "-", "--output", output.toString]) 2)
  IO.FS.writeFile leaf (Verilog.leaf.source.replace "not i;" "not i after 1 ns;")
  let rejected ← invoke (args ++ #["-o", output.toString]) 3
  ensure (rejected.stdout.isEmpty && rejected.stderr.contains "cell.vhdl:" &&
    rejected.stderr.contains "AFTER" && (← IO.FS.readFile output) == expected)
    "a failed export lost its location or damaged the previous module"

/-- Compile a parent and a leaf in separate libraries. Select the leaf
directly as a top even though the last file belongs to the parent library. -/
private def circuitLibraries (dir : FilePath) : IO Unit := do
  let leaf := dir / "inverter.vhdl"
  let parent := dir / "container.vhdl"
  IO.FS.writeFile leaf Verilog.leaf.source
  IO.FS.writeFile parent ("library cells;\n\n" ++ Verilog.parent.source.replace "work.leaf" "cells.leaf")
  let files := #["--work=cells", leaf.toString, "--work", "rtl", parent.toString]
  let value ← invoke (#["eval", "CELLS.leaf", "0"] ++ files) 0
  ensure (value.stdout.trimAscii.toString == "1") "evaluation selected the last library"
  let extended := #["0", "--work", "\\Cell.Lib\\", "--", leaf.toString]
  discard (invoke (#["eval", "\\Cell.Lib\\.leaf"] ++ extended) 0)
  discard (invoke (#["eval", "\\cell.lib\\.leaf"] ++ extended) 1)
  let moduleText ← invoke (#["synth", "rtl.parent", "--generic-map", "n => 2"] ++ files) 0
  let expected ← IO.ofExcept (synthesize Verilog.parent (imports := [Verilog.leaf])
    (genericMap := "n => 2"))
  ensure (moduleText.stdout == expected) "library placement changed the synthesized circuit"

/-- Run the public executable against temporary files and verify its exit contract. -/
def run : IO Unit := IO.FS.withTempDir fun dir => do
  synthesis dir
  circuitLibraries dir
  libraries dir
  budgets dir
  boundsPolicy dir
  topGenerics dir
  counterRun dir
  textInput dir
  namedFiles dir
  packageRun dir
  failures dir
  rejection dir
  IO.println "CLI simulation tests passed for source parity, exports, diagnostics and exit codes."

end LeanVHDLTest.CommandLineTests
