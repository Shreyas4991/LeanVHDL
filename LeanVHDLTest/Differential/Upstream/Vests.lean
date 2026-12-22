/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation
import LeanVHDLTest.Differential.Upstream.Execution

/-!
# Billowitch language tests from GHDL's VESTs collection

The three manifests select positive, analysis-error and simulation-error
cases. We run them in VHDL-2008 mode and keep the original classification
for triage. VESTs targets VHDL-93, so its expectations alone cannot decide
a VHDL-2008 disagreement. No manifest commands are executed as shell code.
-/

namespace LeanVHDLTest.Differential.Upstream

open System LeanVHDL LeanVHDL.ResolvedCore

/-- A manifest entry, including any explicit configuration or top entity. -/
private structure Vest where
  /-- Absolute path to the standalone test source. -/
  path : FilePath
  /-- Original test category, retained even on compiler failures. -/
  group : String
  /-- Optional top-level override from the upstream manifest. -/
  top : Option String
  /-- Direction and local name for a manifest file transfer. -/
  transfer : Option (Bool × String) := none

/-- Only simple local file names can cross the boundary between two runs.
The second name identifies the same file in the manifest's staging area. -/
private def transfer? (args : List String) : IO (Option (Bool × String)) := do
  let files := args.filter (fun a => a.startsWith "INPUT=" || a.startsWith "OUTPUT=")
  if files.isEmpty then return none
  let [arg] := files | throw (IO.userError "multiple file transfers")
  let [mode, paths] := arg.splitOn "=" | throw (IO.userError s!"bad transfer {arg}")
  let [name, staged] := paths.splitOn ":" | throw (IO.userError s!"bad transfer {arg}")
  unless name.startsWith "iofile." && (name.drop 7).toString.toNat?.isSome &&
      staged == "iofiles/" ++ name do throw (IO.userError s!"unexpected file mapping {arg}")
  return some (mode == "OUTPUT", name)

/-- Read enabled tests only. File I/O cases are recorded separately because
their ordered producer/consumer dependencies cannot use a fresh WORK directory. -/
private def manifest (folder : FilePath) (group : String) : IO (List Vest) := do
  let name := if group == "compliant" then "compliant.exp" else "non_compliant.exp"
  let mut entries := #[]
  for line in ← IO.FS.lines (folder / name) do
    let cmd :: file :: args := (line.splitOn " ").filter (!·.isEmpty) | continue
    unless ["run_compliant_test", "run_non_compliant_test"].contains cmd do continue
    let top := (args.find? (·.startsWith "ENTITY=")).map fun arg => (arg.drop 7).toString
    let transfer ← transfer? args
    entries := entries.push ⟨folder / file, if transfer.isSome then "file-io" else group, top, transfer⟩
  if entries.isEmpty then throw (IO.userError s!"empty VESTs manifest {folder / name}")
  return entries.toList

/-- Match the last-entity convention of the upstream Billowitch driver. -/
private def topName (entry : Vest) : IO String := do
  if let some name := entry.top then return name
  let source ← SourceFile.readText entry.path
  for line in (source.splitOn "\n").reverse do
    let words := (line.toLower.replace "\t" " ").splitOn " " |>.filter (!·.isEmpty)
    if let "entity" :: name :: "is" :: _ := words then return name
  return "absent_upstream_top"

/-- Run each test in isolation and record the actual stages on both sides. -/
private def checkVest (entry : Vest) : IO String := IO.FS.withTempDir fun dir => do
  let analyzeOnly := entry.group == "analysis-error" || entry.group == "file-io"
  let top ← if analyzeOnly then pure "" else topName entry
  execute dir entry.path entry.path.toString entry.group top "PASSED TEST" analyzeOnly

/-- Inspect every enabled entry under `vests/vhdl-93/billowitch`. -/
def vests (root report : FilePath) : IO Unit := do
  let dir ← IO.FS.realPath root
  let bad := dir / "non_compliant"
  let positive ← manifest (dir / "compliant") "compliant"
  let analysis ← manifest (bad / "analyzer_failure") "analysis-error"
  let simulation ← manifest (bad / "simulator_failure") "simulation-error"
  inventory (positive ++ analysis ++ simulation) report columns checkVest

/-- A producer may be tested alone or have one dependent reader. -/
private structure FilePair where
  /-- Local name shared by the two designs. -/
  name : String
  /-- The design that creates the file. -/
  writer : Vest
  /-- The next reader in the manifest, before any subsequent write. -/
  reader : Option Vest := none

/-- Follow manifest order. A later write to a reused name starts a new pair. -/
private def filePairs (entries : List Vest) : IO (List FilePair) := do
  let mut pairs : List FilePair := []
  for entry in entries do
    let some (output, name) := entry.transfer | continue
    if output then
      pairs := {name, writer := entry} :: pairs
    else
      let i := pairs.findIdx (·.name == name)
      let some pair := pairs[i]? | throw (IO.userError s!"no producer for {entry.path}")
      if pair.reader.isSome then throw (IO.userError s!"extra reader for {name}")
      pairs := pairs.set i {pair with reader := some entry}
  return pairs.reverse

/-- Preserve typed values in memory across simulations, including arrays and records. -/
private def typedRun (file : SourceFile) (top : String) (files : Simulation.Files) :
    Except Observation Simulation.Trace := do
  let diagnostic := fun (stage : String) (errors : Diagnostics) =>
    let kind := if errors.any (·.code == .unsupported) then stage ++ "-unsupported" else stage
    {stage := kind, detail := SourceFile.formatDiagnostics [file] top errors : Observation}
  let program ← (Semantic.Concurrent.analyzeFilesWithBounds [file] true).mapError (diagnostic "analysis")
  let design ← (Semantic.Concurrent.elaborateProgram program {entity := top}).mapError (diagnostic "elaboration")
  (Simulation.run design {files, maxStatements := 1000000, stopSeverity := some .error}).mapError
    (diagnostic "simulation")

/-- Require the same positive witness as the CLI comparison. -/
private def typedResult (trace : Simulation.Trace) : Observation := Id.run do
  if trace.hasErrors || trace.completion == .severityLimit then
    return ⟨"assertion", (trace.messages.back?.map (·.text)).getD ""⟩
  let reports := trace.messages.filter fun m => m.severity == .note && m.text.contains "PASSED TEST"
  if reports.isEmpty then return ⟨"no-marker", ""⟩
  return ⟨"witness", String.intercalate " / " (reports.toList.map (·.text))⟩

/-- Do not run a dependent reader against an absent or stale file. -/
private def runMember (dir : FilePath) (entry : Vest) (role : String)
    (input : Option Simulation.Files) (ready : Bool) : IO (String × Simulation.Files) := do
  let top ← topName entry
  let blocked : Observation := ⟨"blocked", "Producer supplied no file."⟩
  let (a, files) ← match input with
    | none => pure (blocked, [])
    | some files => do
      let file ← SourceFile.read entry.path
      match typedRun file top files with
      | .error e => pure (e, [])
      | .ok trace => pure (typedResult trace, trace.files)
  let b ← if ready then observe (reference dir entry.path top "PASSED TEST" "error" false)
    else pure blocked
  return (row [entry.path.toString, role, a.stage, b.stage, a.detail, b.detail], files)

/-- Each pair owns a fresh directory. Only GHDL reads its own binary encoding. -/
private def checkPair (pair : FilePair) : IO String := IO.FS.withTempDir fun dir => do
  let (first, files) ← runMember dir pair.writer "write" (some []) true
  let some reader := pair.reader | return first
  let input := (files.lookup pair.name).map fun values => [(pair.name, values)]
  let producer := pair.writer.path.fileName.getD ""
  let (second, _) ← runMember dir reader ("read from " ++ producer) input (← (dir / pair.name).pathExists)
  return first ++ "\n" ++ second

/-- Replay the enabled file cases separately from their individual analysis results. -/
def vestsFiles (root report : FilePath) : IO Unit := do
  let entries ← manifest (← IO.FS.realPath (root / "compliant")) "compliant"
  inventory (← filePairs entries) report columns checkPair

/-- Reviewed configuration tops for the ten manifest runs that leave the
test component unbound. Keep the primary entity observations unchanged.
The names come from each file's outer configuration declaration. -/
private def configuredTops : List (String × String) := [
  ("tc837.vhd", "c01s03b01x00p02n01i00837cfg"),
  ("tc886.vhd", "c10s01b00x00p11n01i00886cfg"),
  ("tc919.vhd", "c10s03b00x00p14n01i00919cfg"),
  ("tc920.vhd", "c10s03b00x00p15n01i00920cfg"),
  ("tc921.vhd", "c10s03b00x00p16n01i00921cfg"),
  ("tc922.vhd", "c10s03b00x00p17n01i00922cfg"),
  ("tc933.vhd", "c10s04b00x00p04n01i00933cfg"),
  ("tc3125.vhd", "c05s02b01x02p08n01i03125cfg"),
  ("tc3127.vhd", "c05s02b01x02p12n01i03127_cfg"),
  ("tc3147.vhd", "c05s02b02x00p08n01i03147cfg")]

/-- Run each configured design in an isolated WORK library. The TSV records
the actual top so the companion report can distinguish both experiments. -/
def vestsConfigurations (root report : FilePath) : IO Unit := do
  let dir ← IO.FS.realPath (root / "compliant")
  let entries := configuredTops.map fun (name, top) =>
    {path := dir / name, top := some top, group := top : Vest}
  inventory entries report columns checkVest

end LeanVHDLTest.Differential.Upstream
