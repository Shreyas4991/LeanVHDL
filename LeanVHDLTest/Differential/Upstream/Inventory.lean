/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Ghdl

/-!
# Comparing VHDL source trees with GHDL

The upstream collections mix legal designs, intentional errors, dependent
units and several language revisions. This inventory compares parsing in
VHDL-2008 mode without requiring any external libraries. It preserves one
row per source so later checks can select self-contained testbenches.
-/

namespace LeanVHDLTest.Differential.Upstream

open System LeanVHDL.ResolvedCore

/-- Select ordinary VHDL sources, excluding scripts and mixed-language helpers. -/
def sources (root : FilePath) : IO (List FilePath) := do
  let files := (← root.walkDir).toList.filter fun p =>
    p.extension.any fun ext => ["vhd", "vhdl"].contains ext.toLower
  if files.isEmpty then throw (IO.userError s!"no VHDL files under {root}")
  return files.mergeSort fun a b => a.toString ≤ b.toString

/-- A tab-separated report must preserve record boundaries even for multiline errors. -/
def row (fields : List String) : String :=
  String.intercalate "\t" (fields.map fun s =>
    ((s.replace "\t" " ").replace "\n" " ").replace "\r" " ")

/-- Record each tool's decision, retaining the first diagnostic and GHDL's
design-unit listing. File listing stops before name resolution. GHDL can
return status zero after a parse error, so inspect its diagnostics too. -/
private def checkSyntax (dir path : FilePath) : IO String := do
  let text ← SourceFile.readText path
  let (lean, message) := match SourceFile.ofText path.toString text with
    | .ok file => if file.tree.source == text then ("ok", "") else ("roundtrip", "")
    | .error e => ("reject", e)
  let result ← ghdl dir #["-f", "--std=08", path.toString]
  let errors := result.stderr.splitOn "\n" |>.filter (·.contains ":error:")
  let reference := if result.stderr.contains "GHDL Bug occurred" || result.exitCode > 1 then "crash"
    else if !errors.isEmpty then "reject"
    else if result.exitCode != 0 then "tool-error"
    else "ok"
  let diagnostic := if reference == "reject" then errors.headD ""
    else if reference == "ok" then "" else result.stderr
  return row [path.toString, lean, reference, message, diagnostic, result.stdout.trimAscii.toString]

/-- Process bounded batches in parallel, copying results in deterministic
path order. Report paths must be new so an earlier baseline cannot be lost. -/
def inventory (paths : List α) (report : FilePath) (header : List String)
    (check : α → IO String) (jobs := 2) : IO Unit := do
  let out ← IO.FS.Handle.mk report .writeNew
  out.putStrLn (row header)
  let mut remaining := paths
  let mut total := 0
  while !remaining.isEmpty do
    let (batch, rest) := remaining.splitAt jobs
    remaining := rest
    let tasks ← batch.mapM fun file => IO.asTask (check file) .dedicated
    for task in tasks do
      let record ← IO.ofExcept (← IO.wait task)
      out.putStrLn record
      -- A producer and its dependent reader share a task but have separate result rows.
      total := total + (record.splitOn "\n").length
    out.flush
  IO.println s!"Wrote {total} records to {report}."

/-- Inspect an entire tree without executing any upstream scripts. -/
def scan (root report : FilePath) : IO Unit := do
  let paths ← sources (← IO.FS.realPath root)
  IO.FS.withTempDir fun dir =>
    inventory paths report ["source", "lean", "ghdl", "leanDiagnostic", "ghdlDiagnostic", "units"]
      (checkSyntax dir)

end LeanVHDLTest.Differential.Upstream
