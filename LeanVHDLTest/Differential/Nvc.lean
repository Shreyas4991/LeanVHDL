/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.Differential.Ghdl

/-!
# VHDL-2008 observations from NVC

Each design gets an isolated WORK library. Separate invocations distinguish a
rejected source from an elaboration error or a failed assertion. A successful
simulation must also supply the bench's completion report or sample stream.
-/

namespace LeanVHDLTest.Differential.Nvc

open System

/-- An outcome and the evidence needed to compare it independently of the other tools. -/
structure Observation where
  /-- Analysis decision, failure category or completion witness. -/
  status : String
  /-- Ordered settled outputs for a sampled design. -/
  values : List String := []
  /-- First relevant diagnostic, without stack frames or command lines. -/
  detail : String := ""
  deriving Lean.ToJson

/-- Fail before starting a run if the optional simulator is missing. -/
def version : IO String := do
  let out ← command "nvc" (← IO.currentDir) #["--version"] 10000
  let line := (out.stdout.splitOn "\n").headD ""
  unless out.exitCode == 0 && line.startsWith "nvc " do
    throw (IO.userError "Expected nvc --version to identify the VHDL simulator")
  return line

/-- Keep report messages in one ordered stream even on failing runs. -/
private def invoke (dir : FilePath) (args : Array String) : IO IO.Process.Output :=
  command "nvc" dir (#["--std=2008", "--messages=compact", "--stderr=none"] ++ args) 30000

/-- Omit process-specific addresses and stack frames from signal reports. -/
private def diagnostic (log : String) (exitCode : UInt32) : String := Id.run do
  let lines := (log.splitOn "\n").filter (!·.isEmpty)
  if let some signal := lines.find? (·.contains "Caught signal") then
    return (signal.splitOn " [address=").headD signal
  let main := lines.find? fun l =>
    [": error:", ": failure:", ": fatal:", "fatal:", "** Fatal:", "** Error:"].any (l.contains ·)
  return main.getD (lines.headD s!"exit {exitCode}")

/-- A simulator abort or a fatal internal error must never count as a
normal analysis rejection. Preserve the command phase in either case. -/
private def failure (stage : String) (out : IO.Process.Output) : Observation := Id.run do
  let log := out.stdout ++ "\n" ++ out.stderr
  let detail := diagnostic log out.exitCode
  let status := if out.exitCode >= 128 || log.contains "Caught signal" ||
      log.contains "fatal signal" || log.contains "Internal error" then "Crash during " ++ stage
    else if stage == "analysis" && detail.contains ": error:" then "Rejected"
    else if detail.contains "out of bounds" || detail.contains "outside of" then "Bound check failure"
    else if detail.contains ": failure:" then "Assertion failed"
    else "Error during " ++ stage
  return {status, detail}

/-- Run either a single analysis or all three phases of the same benchmark. -/
def observe (label source : String) (top : Option String) (bench : Option String := none) :
    IO Observation :=
  withDesign label source fun dir => do
    let mut files := #["fixture.vhdl"]
    if let some text := bench then
      IO.FS.writeFile (dir / "bench.vhdl") text
      files := files.push "bench.vhdl"
    let analysis ← invoke dir (#["-a"] ++ files)
    if analysis.exitCode != 0 then return failure "analysis" analysis
    let some root := top | return {status := "Accepted"}
    let elaboration ← invoke dir #["-e", root]
    if elaboration.exitCode != 0 then return failure "elaboration" elaboration
    let run ← invoke dir #["-r", root, "--exit-severity=error"]
    if run.exitCode != 0 then return failure "simulation" run
    if bench.isSome then return {status := "Samples", values := samples run.stdout}
    if (run.stdout.splitOn "\n").any (fun line =>
        line.contains ": note:" && line.endsWith ": completed") then
      return {status := "Completed"}
    return {status := "No completion report"}

end LeanVHDLTest.Differential.Nvc
