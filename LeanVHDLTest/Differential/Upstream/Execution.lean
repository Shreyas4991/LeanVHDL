/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Upstream.Inventory

/-!
# Executing independent upstream testbenches

Both simulators receive the same input in a private working directory.
Running the CLI out of process isolates timeouts and unexpected compiler
exits. Successful termination alone does not demonstrate that a test ran.
Each positive case supplies a marker that must appear in both transcripts.
-/

namespace LeanVHDLTest.Differential.Upstream

open System

/-- A stage outcome and the first diagnostic or completion witness. -/
structure Observation where
  /-- Distinguish tool failure, compiler rejection and simulation outcomes. -/
  stage : String
  /-- Short evidence suitable for a single column of the inventory. -/
  detail : String := ""

/-- The CLI is built beside the optional comparison executable. -/
private def simulator : IO FilePath := do
  let some dir := (← IO.appPath).parent | throw (IO.userError "missing executable directory")
  let path := dir / (if System.Platform.isWindows then "leanvhdl.exe" else "leanvhdl")
  unless ← path.pathExists do throw (IO.userError s!"missing simulator {path}")
  return path

/-- Run the native CLI with a time limit and distinguish a VHDL diagnostic
from an exception in the runner. Analysis-only cases stop at binding. -/
private def native (dir path : FilePath) (top marker severity : String) : IO Observation := do
  let exe ← simulator
  let result ← command exe.toString dir #["simulate", top, "--stop-severity", severity,
    "--strict-bounds", "--max-statements", "1000000", "--json", "-", path.toString] 60000
  let log := result.stderr.trimAscii.toString
  if result.exitCode == 3 then
    for stage in ["input", "analysis", "elaboration", "simulation"] do
      if log.startsWith (stage ++ " (unsupported):") then return ⟨stage ++ "-unsupported", log⟩
      if log.startsWith (stage ++ ":") then return ⟨stage, log⟩
  if result.exitCode > 1 || !result.stdout.startsWith "{" then
    return ⟨"tool-error", s!"exit {result.exitCode} {log}"⟩
  let json ← IO.ofExcept (Lean.Json.parse result.stdout)
  let messages ← IO.ofExcept ((← IO.ofExcept (json.getObjVal? "messages")).getArr?)
  let mut witnesses := #[]
  let mut diagnostics := #[]
  for msg in messages do
    let text ← IO.ofExcept (msg.getObjValAs? String "text")
    let level ← IO.ofExcept (msg.getObjValAs? String "severity")
    if level == "note" && text.contains marker then witnesses := witnesses.push text
    if level != "note" then diagnostics := diagnostics.push (level ++ " " ++ text)
  if result.exitCode != 0 then return ⟨"assertion", diagnostics.back?.getD log⟩
  if witnesses.isEmpty then return ⟨"no-marker", diagnostics.back?.getD ""⟩
  return ⟨"witness", String.intercalate " / " witnesses.toList⟩

/-- Preserve the cause of an internal failure before truncating the TSV
diagnostic. Earlier semantic errors may occupy the entire excerpt. -/
private def compilerCrash (stage log : String) : Observation :=
  let lines := log.splitOn "\n"
  let cause := lines.find? (fun line => line.contains "cannot handle" || line.startsWith "raised ")
  ⟨"crash", stage ++ " " ++ cause.getD "GHDL Bug occurred"⟩

/-- GHDL's LLVM backend may issue linker messages on stderr even on success. -/
private def reference (dir path : FilePath) (top marker severity : String)
    (analyzeOnly : Bool) : IO Observation := do
  let analysis ← ghdl dir #[if analyzeOnly then "-s" else "-a", "--std=08",
    "-Werror=runtime-error", path.toString]
  let log := analysis.stdout ++ analysis.stderr
  if analysis.exitCode != 0 then
    if log.contains "GHDL Bug occurred" then return compilerCrash "analysis" log
    if analysis.exitCode != 1 then return ⟨"tool-error", log⟩
    return ⟨"analysis", (log.splitOn "\n").headD ""⟩
  if analyzeOnly then return ⟨"accepted", ""⟩
  let result ← ghdl dir #["--elab-run", "--std=08", top, "--assert-level=" ++ severity]
  let output := result.stdout ++ result.stderr
  if result.exitCode != 0 then
    if output.contains "GHDL Bug occurred" then return compilerCrash "elaboration/run" output
    if result.exitCode != 1 then return ⟨"tool-error", output⟩
    let lines := output.splitOn "\n"
    if let some line := lines.find? (fun l => l.contains "(assertion " || l.contains "(report ") then
      return ⟨"assertion", line⟩
    return ⟨"run-error", (lines.find? (·.contains "error")).getD output⟩
  let mut witnesses := #[]
  for line in result.stdout.splitOn "\n" do
    if line.contains marker && (line.contains "(assertion note):" || line.contains "(report note):") then
      witnesses := witnesses.push (((line.splitOn "note): ").drop 1).headD line)
  if !witnesses.isEmpty then return ⟨"witness", String.intercalate " / " witnesses.toList⟩
  return ⟨"no-marker", result.stdout⟩

/-- Keep a failed subprocess visible in the report without skipping later cases. -/
private def observe (action : IO Observation) : IO Observation := do
  try action catch e => return ⟨"tool-error", e.toString⟩

/-- Column names shared by all execution inventories. -/
def columns : List String :=
  ["source", "test", "lean", "ghdl", "leanDiagnostic", "ghdlDiagnostic"]

/-- Test one independent source. A valid negative analysis case cannot reach
elaboration, so the native CLI uses a deliberately absent top in that mode. -/
def execute (dir path : FilePath) (label test top marker : String) (analyzeOnly := false)
    (severity := "error") : IO String := do
  let name := if analyzeOnly then "absent_upstream_top" else top
  let mut a ← observe (native dir path name marker severity)
  if analyzeOnly && a.stage == "elaboration" then a := ⟨"accepted", ""⟩
  let b ← observe (reference dir path name marker severity analyzeOnly)
  return row [label, test, a.stage, b.stage, a.detail.take 450 |>.toString, b.detail.take 450 |>.toString]

end LeanVHDLTest.Differential.Upstream
