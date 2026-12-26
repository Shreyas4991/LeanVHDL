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

/-- The LLVM analyzer has separate failures for unconstrained converters,
missing constraints and nested templates. Accept only the observed site. -/
private def conversionCrash (label log : String) : Bool := Id.run do
  if !log.contains "ghdl1-llvm" then return false
  if label == "localTemplate" then
    return log.contains "terminated by unhandled exception" &&
      log.contains "raised CONSTRAINT_ERROR : erroneous memory access"
  let site ← match label with
    | "inoutBounds" | "inputBounds" | "linkageBounds" | "conflictingBounds" =>
      pure "trans-chap4.adb:3698"
    | "missingParameterBounds" => pure "trans-chap5.adb:735"
    | "nestedTemplate" => pure "vhdl-sem_inst.adb:94"
    | _ => return false
  return log.contains "GHDL Bug occurred" &&
    log.contains ("raised ADA.ASSERTIONS.ASSERTION_ERROR : " ++ site)

/-- Recognize only the diagnostics observed for each design. -/
private def analysisFailure (label log : String) : Option String := do
  if conversionCrash label log then return "Compiler crash"
  match label with
  | "outwardOnly" | "inwardOnly" | "inertialInput" =>
    let reason := match label with
      | "outwardOnly" => "out conversion without corresponding in conversion"
      | "inwardOnly" => "in conversion without corresponding out conversion"
      | _ => "unexpected token 'inertial' in a primary"
    guard (log.contains reason && !log.contains "GHDL Bug occurred")
    return "Rejected"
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
    | "markBounds" | "fixedLinkage" =>
      let detail := if label == "markBounds" then "bounds 1 / 3" else "linkage transfer"
      if log.contains ("@0ms:(assertion failure): " ++ detail) then return some "Assertion failed"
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

/-- Require a specific rejection or a reproduced compiler failure. -/
private def compareInvalidConversion (dir : System.FilePath) (label version : String) : IO String := do
  let result ← analyze dir
  let log := result.stdout ++ result.stderr
  unless result.exitCode == 1 do throw (IO.userError (describe result))
  if version.startsWith "GHDL 6.0.0 " && version.contains "llvm" && conversionCrash label log then
    return "Compiler crash"
  let reason ← match label with
    | "unconnectedOutput" => pure "unconstrained port \"q\" must be connected"
    | "signalInput" | "signalOutput" => pure "interface of function must be a constant interface"
    | "missingResultBounds" => pure "type of actual conversion must be fully constrained"
    | "lateTemplateMask" => pure "no declaration for \"mask\""
    | _ => throw (IO.userError (describe result))
  unless log.contains reason && !log.contains "GHDL Bug occurred" do
    throw (IO.userError (describe result))
  return "Rejected"

/-- Share the native checks, stage-specific GHDL diagnostics and exact source text
with other comparison drivers. An absent top denotes analysis alone. -/
def compareAll (version : String)
    (emit : String → String → Option String → String → String → IO Unit) : IO Unit := do
  LanguageTests.run
  for (label, source) in LanguageTests.designs do
    let stage ← withDesign label source fun dir => compareBench dir label version
    emit label source (some (LanguageTests.top label)) "Completed" stage
  for (label, source, _) in LanguageTests.invalidConversionDesigns do
    let stage ← withDesign label source fun dir => compareInvalidConversion dir label version
    emit label source none "Rejected" stage
  let indexStage ← withDesign "nonstaticPortIndex" LanguageTests.nonstaticPortIndex fun dir =>
    compareNonstaticPort dir version
  emit "nonstaticPortIndex" LanguageTests.nonstaticPortIndex none "Rejected" indexStage
  for (label, source) in LanguageTests.invalidScalarRanges ++ LanguageTests.invalidCallRanges do
    let stage ← withDesign label source fun dir => compareRange dir label version
    emit label source (some "bench") "Bound check failure" stage
  let stage ← withDesign "changedResult" LanguageTests.changedResult fun dir => compareResultMark dir version
  emit "changedResult" LanguageTests.changedResult none "Rejected" stage

/-- Record outcomes only after every native assertion and diagnostic passes. -/
def run (version : String) : IO Unit :=
  compareAll version fun label _ _ lean stage => do
    Results.record "Language" label lean stage
    IO.println s!"Language {label}  LeanVHDL {lean}  GHDL {stage}"

end LeanVHDLTest.Differential.Language
