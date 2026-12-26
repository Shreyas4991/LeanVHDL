/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Source
import LeanVHDLTest.Results

/-!
# Running GHDL comparisons

The optional comparison suites run GHDL on the same VHDL designs that LeanVHDL analyzes.
Each fixture has a private working directory and a fresh WORK library. The process runner
collects both output streams and bounds the time spent on each invocation.
-/

namespace LeanVHDLTest.Differential

open System LeanVHDL.ResolvedCore

/-- Run one comparison command. Drain both pipes concurrently so a long diagnostic or
hierarchy listing cannot block the child while the parent waits for completion. -/
def command (cmd : String) (dir : FilePath) (args : Array String) (timeoutMs : Nat)
    (input : String := "") : IO IO.Process.Output := do
  let config : IO.Process.SpawnArgs := {
    cmd, args, cwd := some dir, stdin := .null, stdout := .piped,
    stderr := .piped, setsid := true }
  let child ← if input.isEmpty then IO.Process.spawn config else do
    -- Supply one short TEXTIO record and close the pipe before waiting for EOF.
    let child ← IO.Process.spawn {config with stdin := .piped}
    let (stream, child) ← child.takeStdin
    stream.putStr input
    stream.flush
    pure child
  let stdout ← IO.asTask child.stdout.readBinToEnd .dedicated
  let stderr ← IO.asTask child.stderr.readBinToEnd .dedicated
  let deadline := (← IO.monoMsNow) + timeoutMs
  while (← child.tryWait).isNone do
    if (← IO.monoMsNow) ≥ deadline then
      child.kill
      discard child.wait
      let invocation := String.intercalate " " (cmd :: args.toList)
      throw (IO.userError s!"{invocation} timed out after {timeoutMs} ms")
    IO.sleep 5
  return {
    exitCode := ← child.wait
    stdout := LeanVHDL.VHDLFrontEnd.decodeSourceText (← IO.ofExcept (← IO.wait stdout))
    stderr := LeanVHDL.VHDLFrontEnd.decodeSourceText (← IO.ofExcept (← IO.wait stderr)) }

/-- Only marked samples belong to the comparison. Report counts are checked
independently so a failed run cannot pass with an empty transcript. -/
def samples (log : String) : List String :=
  (log.splitOn "\n").filterMap fun line =>
    match line.splitOn "sample " with
    | [_, bits] => some bits.trimAscii.toString
    | _ => none

/-- Run GHDL with a wall-clock limit, retaining output for negative test cases. -/
def ghdl (dir : FilePath) (args : Array String) (timeoutMs : Nat := 30000) :
    IO IO.Process.Output :=
  command "ghdl" dir args timeoutMs

/-- Include the exit status and both output streams in a comparison failure. -/
def describe (output : IO.Process.Output) : String :=
  s!"GHDL exited with {output.exitCode}\n{output.stdout}{output.stderr}"

/-- Probe GHDL once so a missing executable gives a single actionable error. -/
def ghdlVersion : IO String := do
  let output ← try
    ghdl (← IO.currentDir) #["--version"]
  catch e =>
    throw (IO.userError s!"Optional comparisons require ghdl on PATH. {e}")
  unless output.exitCode == 0 do throw (IO.userError (describe output))
  return String.intercalate "\n" ((output.stdout.splitOn "\n").take 3)

/-- Require success for a command that should produce a simulation or a compiled design. -/
def checkedGhdl (dir : FilePath) (args : Array String) : IO IO.Process.Output := do
  let output ← ghdl dir args 60000
  unless output.exitCode == 0 do
    throw (IO.userError s!"ghdl {String.intercalate " " args.toList}\n{describe output}")
  return output

/-- Distinguish a reported design error from a tool crash or a missing diagnostic. -/
def accepted (output : IO.Process.Output) : IO Bool := do
  if output.exitCode == 0 then return true
  let log := output.stdout ++ output.stderr
  let diagnostic := log.contains "fixture.vhdl:" || log.contains "error during elaboration" ||
    log.contains "several sources for unresolved signal"
  unless output.exitCode == 1 && diagnostic && !log.contains "GHDL Bug occurred" do
    throw (IO.userError (describe output))
  return false

/-- Write a fixture in an isolated library and label failures before removing its files. -/
def withDesign (label source : String) (check : FilePath → IO α) : IO α := do
  try
    IO.FS.withTempDir fun dir => do
      IO.FS.writeFile (dir / "fixture.vhdl") source
      check dir
  catch error =>
    throw (IO.userError s!"{label}: {error}")

/-- Analyze the design in the current fixture's WORK library. -/
def analyze (dir : FilePath) : IO IO.Process.Output :=
  ghdl dir #["-a", "--std=08", "fixture.vhdl"]

/-- The expected outcome distinguishes syntax errors from later rejections. -/
inductive Expectation where
  /-- The complete analysis or elaboration must succeed. -/
  | accept
  /-- Parsing must succeed before the analyzer or elaborator rejects the design. -/
  | reject
  /-- The VHDL grammar itself excludes the input. -/
  | syntaxError
  deriving BEq

/-- A design with an expected acceptance decision at one stage of analysis. -/
structure Fixture where
  /-- Short description of the language rule under test. -/
  label : String
  /-- Stage at which checking should succeed or reject the design. -/
  expected : Expectation
  /-- Complete design text shared by both implementations. -/
  source : String
  /-- Entity or configuration to elaborate for hierarchy comparisons. -/
  top : String := "t"

/-- The reference compiler reports a single decision for parsing and analysis. -/
def Fixture.shouldAccept (f : Fixture) : Bool :=
  f.expected == .accept

/-- Check the frontend separately so an unexpected parse error cannot satisfy a
negative test for a type rule, driver conflict or binding failure. -/
def Fixture.checkLean (f : Fixture) (check : List SourceFile → Result α) : IO (Option α) := do
  let file ← match SourceFile.ofText "fixture.vhdl" f.source with
    | .error message =>
      if f.expected == .syntaxError then return none
      throw (IO.userError s!"unexpected parse failure: {message}")
    | .ok file => pure file
  if f.expected == .syntaxError then
    throw (IO.userError "the parser accepted invalid syntax")
  match check [file] with
  | .ok value =>
    unless f.shouldAccept do throw (IO.userError "LeanVHDL unexpectedly accepted the design")
    return some value
  | .error errors =>
    if f.shouldAccept then throw (IO.userError s!"LeanVHDL rejected the design: {repr errors}")
    return none

/-- Check each declaration or behavior fixture against both analyzers. -/
def checkAnalysis (stage : String) (cases : List Fixture)
    (check : List SourceFile → Result α) : IO Unit := do
  for f in cases do
    withDesign f.label f.source fun dir => do
      discard (f.checkLean check)
      let output ← analyze dir
      unless (← accepted output) == f.shouldAccept do
        throw (IO.userError s!"expected acceptance={f.shouldAccept}\n{describe output}")
    Results.matched stage f.label (Results.acceptance f.shouldAccept)
  IO.println s!"{stage}: {cases.length} GHDL comparisons passed."

end LeanVHDLTest.Differential
