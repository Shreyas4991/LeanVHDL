/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Ghdl
import LeanVHDLTest.Standard.NumericFamilies

/-!
# Comparing IEEE numeric packages with GHDL

The native suite supplies all the embedded testbenches. This runner compares
their TEXTIO records, reports and warnings with a separate simulation.
Two minimal fixtures probe static evaluation of named associations. The
runner prints known differences and fails on any new result or tool error.
-/

namespace LeanVHDLTest.Differential.Numeric

open LeanVHDL LeanVHDLTest.StandardNumeric

/-- Only the observed release may exhibit the two documented static evaluation failures. -/
private def knownVersion (version : String) : Bool :=
  version.startsWith "GHDL 6.0.0 "

/-- Extract report payloads without file names, source positions or times. -/
private def reports (lines : List String) : List String :=
  lines.filterMap fun line => do
    let [_, text] := line.splitOn "(report note): " | none
    return text

/-- Compare records in order and label the operands of a failing arithmetic row. -/
private def checkRows (label : String) (actual expected : List String) : IO Unit := do
  unless actual.length == expected.length do
    throw (IO.userError s!"{label} produced {actual.length} rows, GHDL produced {expected.length}")
  for a in actual, b in expected, i in [:actual.length] do
    if a != b then
      let key := if label == "pairs" then s!"inputs {i / 16} and {i % 16}" else s!"row {i + 1}"
      throw (IO.userError s!"{label}, {key}, LeanVHDL {a}, GHDL {b}")

/-- Run one source unchanged in both engines. A future corrected GHDL result
passes through the ordinary comparison, without a version exception. -/
def compareBench (version label : String) (source : VHDLFrontEnd.CST.Tree)
    (input : List String := []) (rowCount : Option Nat := none)
    (expectedErrors : Nat := 0) (suite : String := "Numeric") : IO Unit :=
    withDesign label source.source fun dir => do
  let lean ← IO.ofExcept (LeanVHDL.trace source (limits := {inputLines := input}))
  let errors := lean.messages.filter (·.severity == .error)
  if errors.size != expectedErrors || lean.hasErrors != (expectedErrors != 0) then
    throw (IO.userError s!"unexpected LeanVHDL assertion status in {label}")
  let notes := lean.messages.toList.filterMap fun m =>
    if m.severity == .note then some m.text else none
  let analysis ← analyze dir
  if analysis.exitCode != 0 then
    let log := analysis.stdout ++ analysis.stderr
    if knownVersion version && label == "negativeOrder" && notes == ["1011"] &&
        log.contains "GHDL Bug occurred" &&
        log.contains "raised CONSTRAINT_ERROR : synth-vhdl_eval.adb:642 range check failed" then
      Results.record suite label "1011" "Compiler crash"
      IO.println "Known difference in negativeOrder. GHDL treats ARG = -5 as SIZE and aborts at line 642."
      return
    throw (IO.userError (describe analysis))
  let threshold := if expectedErrors != 0 then "failure" else "error"
  let result ← command "ghdl" dir #["--elab-run", "--std=08", "bench", "--assert-level=" ++ threshold]
    60000 (String.join (input.map (· ++ "\n")))
  unless result.exitCode == 0 do throw (IO.userError (describe result))
  let output := result.stdout.replace "\r\n" "\n"
  unless output.isEmpty || output.endsWith "\n" do throw (IO.userError "incomplete GHDL output")
  let lines := (output.splitOn "\n").dropLast
  let errors := lines.filter fun line =>
    line.contains "(assertion error): " || line.contains "(report error): "
  unless errors.length == expectedErrors do
    throw (IO.userError s!"{label} expected {expectedErrors} errors, GHDL issued {errors.length}")
  let records := lines.filter fun line =>
    !line.contains "(report note): " && !line.contains "(assertion warning): " &&
      !line.contains "(assertion error): " && !line.contains "(report error): "
  if let some count := rowCount then
    unless records.length == count do
      throw (IO.userError s!"{label} expected {count} rows, got {records.length}")
  checkRows label lean.outputLines.toList records
  let observed := reports lines
  if knownVersion version && label == "namedOrder" && notes == List.replicate 4 "0110" &&
      observed == ["0110", "0110", "0110", "000100"] then
    IO.println "Known difference in namedOrder. GHDL folds ARG = 6, SIZE = 4 as ARG = 4, SIZE = 6."
  else
    checkRows label notes observed
  -- The LLVM backend repeats static warnings at the same file, line and
  -- column during elaboration. Keep every runtime assertion, even at the
  -- same simulation time, and discard only reprints of analysis warnings.
  let analysisLines := (analysis.stdout ++ analysis.stderr).splitOn "\n"
  let runLines := (result.stdout ++ result.stderr).splitOn "\n"
  let log := analysisLines ++ runLines.filter (fun line =>
    !(line.contains ":warning: " && analysisLines.contains line))
  let diagnostics := log.filterMap fun line => do
    let packageName := if line.contains "NUMERIC_BIT." then "NUMERIC_BIT." else "NUMERIC_STD."
    let [_, text] := line.splitOn packageName | none
    return packageName ++ text.trimAscii.toString
  let messages := lean.messages.toList.filterMap fun m =>
    if m.severity != .note then some m.text else none
  checkRows label messages.mergeSort diagnostics.mergeSort
  if notes == observed then
    Results.matched suite label "Completed"
      s!"{records.length} records, {notes.length} reports, {messages.length} diagnostics"
  else
    Results.record suite label (String.intercalate ", " notes) (String.intercalate ", " observed)
  IO.println s!"Checked {label}. Records {records.length}, reports {notes.length}."

/-- Compare the arithmetic, boundary, I/O and static evaluation fixtures. -/
def run (version : String) : IO Unit := do
  compareBench version "pairs" pairs
  compareBench version "bitPairs" (← NumericFamilies.bitPairs) (rowCount := some 256)
  for (label, bench) in NumericFamilies.benches do compareBench version label bench
  withDesign "mixedFamilies" NumericFamilies.mixedFamilies.source fun dir => do
    NumericFamilies.checkMixedFamilies
    if ← accepted (← analyze dir) then
      throw (IO.userError "GHDL accepted incompatible numeric vector types")
    Results.matched "Numeric" "mixedFamilies" "Rejected"
  compareBench version "mixed" mixed
  compareBench version "constants" constants
  compareBench version "wide" wide
  compareBench version "streams" streams ["FD 10101 1D"]
  compareBench version "multiply-accumulate" Examples.MultiplyAccumulate.source
  compareBench version "bitZeroDivisor" (← NumericFamilies.bitZeroDivisor) (expectedErrors := 3)
  compareBench version "zeroDivisor" zeroDivisor (expectedErrors := 3)
  withDesign "mixedTypes" mixedTypes.source fun dir => do
    let .error [bad] := Simulation.runFiles [{name := "mixedTypes", tree := mixedTypes}] {entity := "bench"}
      | throw (IO.userError "implicit signed/unsigned mixing was accepted")
    unless bad.code == .typeMismatch && !(← accepted (← analyze dir)) do
      throw (IO.userError "different acceptance of implicit signed/unsigned mixing")
    Results.matched "Numeric" "mixedTypes" "Rejected"
    IO.println "Both analyzers rejected implicit signed/unsigned mixing."
  compareBench version "namedOrder" namedOrder
  compareBench version "negativeOrder" negativeOrder

end LeanVHDLTest.Differential.Numeric
