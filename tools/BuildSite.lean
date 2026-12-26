/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Clock
import LeanVHDLTest.Examples.LeanFiles.Delay.Inertial
import LeanVHDLTest.Examples.LeanFiles.Register
import LeanVHDLTest.Examples.LeanFiles.Sequential.Counter

/-!
# Simulation examples and test results for the LeanVHDL project page

The page displays the same quotations and waveform component as the editor.
Each example runs once during the build. Its displayed samples and downloads
come from one trace. The GHDL table uses the same statistics as the test reports.
-/

open LeanVHDL LeanVHDLTest.Examples

/-- A self-contained example selected from the native test library. -/
private structure Demo where
  /-- Stable filename stem for the downloads. -/
  name : String
  /-- Original module path relative to the embedded examples directory. -/
  file : String
  /-- Parsed quotation used for both the code listing and simulation. -/
  source : VHDLFrontEnd.CST.Tree
  /-- Inclusive bound in nanoseconds for a free-running clock. -/
  untilNs : Option Nat := none

/-- Run one testbench and prepare the props expected by the interactive viewer. -/
private def Demo.build (demo : Demo) (output : System.FilePath) : IO Lean.Json := do
  let limits := demo.untilNs.map (fun n => Simulation.Limits.untilTime (.of n .ns))
  let result ← IO.ofExcept (LeanVHDL.trace demo.source (limits := limits.getD {}))
  if result.hasErrors || result.signals.isEmpty || result.events.isEmpty then
    throw (IO.userError s!"{demo.name} produced no usable waveform")
  if let some n := demo.untilNs then
    unless result.elapsed == .of n .ns do
      throw (IO.userError s!"{demo.name} ended before the requested bound")
  let wave ← IO.ofExcept (Widgets.Waveform.ofTrace result (interactive := true))
  result.writeVcd (output / (demo.name ++ ".vcd"))
  result.writeJson (output / (demo.name ++ ".json"))
  let bound := (demo.untilNs.map fun n => s!" (until := {n} ns)").getD ""
  let code := "import LeanVHDL\n\n" ++
    "vhdl source where" ++ demo.source.source ++ "end vhdl\n\n#trace_vhdl source" ++ bound
  return Lean.Json.mkObj [
    ("name", demo.name), ("file", demo.file), ("code", code), ("wave", Lean.toJson wave)]

/-- Render only numeric fields from the report. Crashes are already included
in the number of differences and must not be added to the total again. -/
private def comparisonCells (report : Lean.Json) : Except String String := do
  let fields := ["rows", "same", "different", "ghdl_crash"]
  let values ← fields.mapM (report.getObjValAs? Nat)
  return String.join (values.map fun n => s!"<td>{n}</td>")

/-- Fill the selected rows of the HTML template and verify that the version
in the introduction applies to every displayed comparison. -/
private def comparisonPage (html : String) (stats : Lean.Json) : Except String String := do
  let mut page := html
  let mut version := ""
  for (key, report) in ← stats.getObj? do
    let marker := "<!-- counts:" ++ key ++ " -->"
    unless page.contains marker do continue
    let compiler ← report.getObjValAs? String "compiler"
    let "GHDL" :: rev :: _ := compiler.splitOn " "
      | throw s!"Missing GHDL version for {key}"
    unless !rev.isEmpty && rev.toList.all (fun c => c.isDigit || c == '.') do
      throw s!"Invalid GHDL version for {key}"
    unless version.isEmpty || version == rev do
      throw "The selected snapshots use different GHDL versions"
    version := rev
    page := page.replace marker (← comparisonCells report)
  if version.isEmpty || page.contains "<!-- counts:" then
    throw "Missing GHDL statistics for the project page"
  return page.replace "{{ghdl-version}}" version

/-- Emit a browser module with the shared viewer and precomputed examples. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the site output directory")
  let demos : Array Demo := #[
    ⟨"clock", "Clock.lean", Clock.source, some 20⟩,
    ⟨"register", "Register.lean", Register.source, some 20⟩,
    ⟨"counter", "Sequential/Counter.lean", Sequential.Counter.source, some 50⟩,
    ⟨"delay", "Delay/Inertial.lean", Delay.Inertial.source, none⟩]
  let output := System.FilePath.mk path
  let stats ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "tests/data/statistics.json"))
  let html ← IO.FS.readFile "docs/site/index.html"
  IO.FS.writeFile (output / "index.html") (← IO.ofExcept (comparisonPage html stats))
  let examples ← demos.mapM (·.build output)
  let script := "/* LeanVHDL Contributors · GPL-3.0-only */\n" ++
    "window.LeanVHDL = (() => {\n" ++ Widgets.viewerCore ++
    "\nreturn {WaveformView, examples: " ++ (Lean.Json.arr examples).compress ++ "};\n})();\n"
  IO.FS.writeFile (output / "waveforms.js") script
