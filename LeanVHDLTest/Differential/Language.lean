/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDLTest.Differential.Ghdl
import LeanVHDLTest.Simulation.Language

/-!
# Comparing VHDL-2008 language semantics with GHDL

The native and reference simulators execute the same self-checking designs.
Only the recorded diagnostic for a particular fixture and compiler qualifies
as a known difference. A corrected compiler can pass by reaching the final report.
-/

namespace LeanVHDLTest.Differential.Language

/-- Recognize only the diagnostics observed for each design. -/
private def analysisFailure (label log : String) : Option String := do
  match label with
  | "shadowedPortIndex" =>
    guard (log.contains "GHDL Bug occurred" && log.contains "can't match \"q\" with type integer" &&
      log.contains "eval_pos: cannot handle IIR_KIND_INTERFACE_SIGNAL_DECLARATION")
    return "Compiler crash"
  | "genericIndex" =>
    guard (log.contains "GHDL Bug occurred" && log.contains "ghdl1-llvm" &&
      log.contains "ADA.ASSERTIONS.ASSERTION_ERROR : vhdl-evaluation.adb:505")
    return "Compiler crash"
  | "dynamicChoice" =>
    guard (log.contains "GHDL Bug occurred" && log.contains "ghdl1-llvm" &&
      log.contains "ADA.ASSERTIONS.ASSERTION_ERROR : trans-chap7.adb:3527")
    return "Compiler crash"
  | "functionPath" =>
    guard (log.contains "GHDL Bug occurred" &&
      log.contains "path_add_element: cannot handle IIR_KIND_FUNCTION_BODY")
    return "Compiler crash"
  | "writeFormat" =>
    guard (log.contains "cannot resolve overloading for subprogram call" &&
      log.contains "write(l, x, format =>" && log.contains "write(l, 12.375," && !log.contains "GHDL Bug occurred")
    return "Rejected"
  | "groups" =>
    guard (log.contains "GHDL Bug occurred" && log.contains "sem_user_attribute: cannot handle IIR_KIND_GROUP_DECLARATION")
    return "Compiler crash"
  | "emptyTail" =>
    guard (log.contains "not enough elements in group constituent list" && !log.contains "GHDL Bug occurred")
    return "Rejected"
  | "rebound" =>
    guard (log.contains "for default port binding of binding indication" &&
      log.contains "not compatible with type of port" && !log.contains "GHDL Bug occurred")
    return "Rejected"
  | "octal" =>
    guard (log.contains "invalid character in a octal bit string" && !log.contains "GHDL Bug occurred")
    return "Rejected"
  | "resolution" =>
    guard (log.contains "GHDL Bug occurred" && log.contains "ghdl1-llvm" &&
      log.contains "ADA.ASSERTIONS.ASSERTION_ERROR : vhdl-nodes.adb:862")
    return "Compiler crash"
  | "cases" =>
    guard (log.contains "GHDL Bug occurred" && log.contains "ghdl1-llvm" &&
      log.contains "ADA.ASSERTIONS.ASSERTION_ERROR : trans-chap7.adb:5772")
    return "Compiler crash"
  | _ => none

/-- Confirm a signal abort by running the generated executable directly.
A failing wrapper alone cannot establish the cause. -/
private def executionFailure (dir : System.FilePath) (label : String)
    (result : IO.Process.Output) : IO (Option String) := do
  let log := result.stdout ++ result.stderr
  if result.exitCode == 1 && !log.contains "GHDL Bug occurred" then
    match label with
    | "matching" | "weak" =>
      let detail := if label == "matching" then "@3ns:(assertion failure): wildcard missed"
        else "@0ms:(assertion failure): weak level missed"
      if log.contains detail then return some "Assertion failed"
    | "dynamicTarget" =>
      if log.contains "bound check failure at fixture.vhdl:8" && log.contains ".bench(rtl).P0" then
        return some "Bound check failure"
    | "realExponent" =>
      if log.contains "@0ms:(assertion failure): missing signed exponent" then
        return some "Assertion failed"
    | "packagePaths" =>
      if log.contains "NULL access dereferenced" && log.contains "error during elaboration" then
        return some "Null access"
    | _ => pure ()
  if ["external", "nullFormal"].contains label && result.exitCode == 255 && (← (dir / "bench").pathExists) then
    let direct ← command "./bench" dir #["--assert-level=error"] 30000
    if direct.exitCode == 134 && direct.stdout.isEmpty && direct.stderr.isEmpty then
      return some "Executable abort"
  return none

/-- Require successful execution or a version-specific, reproduced difference. -/
private def compareBench (dir : System.FilePath) (label version : String) : IO String := do
  let known := version.startsWith "GHDL 6.0.0 " && version.contains "llvm"
  let analysis ← analyze dir
  if analysis.exitCode != 0 then
    if known && analysis.exitCode == 1 then
      if let some stage := analysisFailure label (analysis.stdout ++ analysis.stderr) then return stage
    throw (IO.userError (describe analysis))
  let result ← ghdl dir #["--elab-run", "--std=08", LanguageTests.top label, "--assert-level=error"]
  if result.exitCode == 0 && result.stdout.trimAscii.toString.endsWith "(report note): completed" then
    return "Completed"
  if known then
    if let some stage ← executionFailure dir label result then return stage
  throw (IO.userError (describe result))

/-- Accept a specific range diagnostic. The pinned compiler may complete
only those invalid expressions for which a missing check is documented. -/
private def compareRange (dir : System.FilePath) (label version : String) : IO String := do
  let analysis ← analyze dir
  if analysis.exitCode != 0 then throw (IO.userError (describe analysis))
  let result ← ghdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
  let log := result.stdout ++ result.stderr
  if result.exitCode == 1 && log.contains "bound check failure at" &&
      !log.contains "GHDL Bug occurred" then return "Bound check failure"
  let missed := (label.startsWith "range" && label != "rangeVal") || label == "qualifiedBound"
  if missed && version.startsWith "GHDL 6.0.0 " && version.contains "llvm" &&
      result.exitCode == 0 && result.stdout.trimAscii.toString.endsWith "(report note): completed" then
    return "Completed"
  throw (IO.userError s!"{label} expected a prefix bound check\n{describe result}")

/-- Check the result subtype mark separately from the overload profile. -/
private def compareResultMark (dir : System.FilePath) (version : String) : IO String := do
  let result ← analyze dir
  let log := result.stdout ++ result.stderr
  if result.exitCode == 1 && log.contains "does not conform with specification" &&
      !log.contains "GHDL Bug occurred" then return "Rejected"
  if result.exitCode == 0 && version.startsWith "GHDL 6.0.0 " && version.contains "llvm" then
    return "Accepted"
  throw (IO.userError (describe result))

/-- GHDL diagnoses the nonstatic selector before attempting to fold it.
Preserve the compiler crash separately from an ordinary rejection. -/
private def compareNonstaticPort (dir : System.FilePath) (version : String) : IO String := do
  let result ← analyze dir
  let log := result.stdout ++ result.stderr
  unless result.exitCode == 1 && log.contains "index expression must be locally static" do
    throw (IO.userError (describe result))
  if !log.contains "GHDL Bug occurred" then return "Rejected"
  if version.startsWith "GHDL 6.0.0 " && version.contains "llvm" &&
      log.contains "eval_pos: cannot handle IIR_KIND_INTERFACE_CONSTANT_DECLARATION" then
    return "Compiler crash"
  throw (IO.userError (describe result))

/-- Record outcomes only after every native assertion and diagnostic passes. -/
def run (version : String) : IO Unit := do
  LanguageTests.run
  for (label, source) in LanguageTests.designs do
    let stage ← withDesign label source fun dir => compareBench dir label version
    Results.record "Language" label "Completed" stage
    IO.println s!"Language {label}  LeanVHDL completed  GHDL {stage}"
  let indexStage ← withDesign "nonstaticPortIndex" LanguageTests.nonstaticPortIndex fun dir =>
    compareNonstaticPort dir version
  Results.record "Language" "nonstaticPortIndex" "Rejected" indexStage
  IO.println s!"Language nonstaticPortIndex  LeanVHDL rejected  GHDL {indexStage}"
  for (label, source) in LanguageTests.invalidScalarRanges ++ LanguageTests.invalidCallRanges do
    let stage ← withDesign label source fun dir => compareRange dir label version
    Results.record "Language" label "Bound check failure" stage
    IO.println s!"Language {label}  LeanVHDL bound check failure  GHDL {stage}"
  let stage ← withDesign "changedResult" LanguageTests.changedResult fun dir => compareResultMark dir version
  Results.record "Language" "changedResult" "Rejected" stage
  IO.println s!"Language changedResult  LeanVHDL rejected  GHDL {stage}"

end LeanVHDLTest.Differential.Language
