/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Upstream.Execution

/-!
# Billowitch language tests from GHDL's VESTs collection

The three manifests select positive, analysis-error and simulation-error
cases. We run them in VHDL-2008 mode and keep the original classification
for triage. VESTs targets VHDL-93, so its expectations alone cannot decide
a VHDL-2008 disagreement. No manifest commands are executed as shell code.
-/

namespace LeanVHDLTest.Differential.Upstream

open System LeanVHDL.ResolvedCore

/-- A manifest entry, including any explicit configuration or top entity. -/
private structure Vest where
  /-- Absolute path to the standalone test source. -/
  path : FilePath
  /-- Original test category, retained even on compiler failures. -/
  group : String
  /-- Optional top-level override from the upstream manifest. -/
  top : Option String

/-- Read enabled tests only. File I/O cases are recorded separately because
their ordered producer/consumer dependencies cannot use a fresh WORK directory. -/
private def manifest (folder : FilePath) (group : String) : IO (List Vest) := do
  let name := if group == "compliant" then "compliant.exp" else "non_compliant.exp"
  let mut entries := #[]
  for line in ← IO.FS.lines (folder / name) do
    let cmd :: file :: args := (line.splitOn " ").filter (!·.isEmpty) | continue
    unless ["run_compliant_test", "run_non_compliant_test"].contains cmd do continue
    let top := (args.find? (·.startsWith "ENTITY=")).map fun arg => (arg.drop 7).toString
    let io := args.any (fun arg => arg.startsWith "INPUT=" || arg.startsWith "OUTPUT=")
    entries := entries.push ⟨folder / file, if io then "file-io" else group, top⟩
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
