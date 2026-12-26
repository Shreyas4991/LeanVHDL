/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Ghdl
import LeanVHDLTest.Simulation.Composite
import LeanVHDLTest.Results

/-!
# Comparing self-checking simulation benches

The same design runs through the native checks and an isolated GHDL work
library. Each result records the actual stage reached. Version-specific
failures require a matching fixture and diagnostic. Successful analysis
always proceeds to elaboration and execution.
-/

namespace LeanVHDLTest.Differential.CompositeChecks

open System

/-- Recognize the LLVM translation failures recorded in the ledger.
A successful compilation must still execute the entire bench. -/
private def targetFailure (version label : String) (analysis : IO.Process.Output) : Bool :=
  let log := analysis.stdout ++ analysis.stderr
  version.startsWith "GHDL 6.0.0 " && analysis.exitCode == 1 &&
    log.contains "GHDL Bug occurred" && log.contains "ghdl1-llvm" && match label with
    | "sliceExtrema" => log.contains "CONSTRAINT_ERROR : trans.adb:1468 access check failed"
    | "delayedSliceControl" => log.contains "CONSTRAINT_ERROR : trans-chap14.adb:756 access check failed"
    | "nested" => log.contains "CONSTRAINT_ERROR : trans-chap8.adb:3461 access check failed"
    | "component" | "binding" => log.contains "CONSTRAINT_ERROR : trans-chap9.adb:1273 access check failed"
    | "genericentity" | "seeded" => log.contains "CONSTRAINT_ERROR : trans-chap9.adb:2312 access check failed"
    | "named-target" => log.contains "translate_variable_array_aggr: cannot handle IIR_KIND_CHOICE_BY_EXPRESSION"
    | "slice-target" | "overlap" => log.contains "CONSTRAINT_ERROR : trans-chap3.adb:1191 access check failed"
    | _ => false

/-- Reproduce the later stage reached by GHDL 6.0.0 for a small set of
invalid guard declarations. Verify an abort directly on the generated LLVM
executable so a nonzero wrapper exit alone never qualifies as a crash. -/
private def guardRejection (dir : System.FilePath) (label : String) : IO String := do
  let run ← ghdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
  let log := run.stdout ++ run.stderr
  match label with
  | "guard-mark" | "guard-scope" =>
    if run.exitCode == 0 && run.stdout.trimAscii.toString.endsWith "(report note): completed" then
      return "Accepted"
  | "guard-late" | "guard-header" =>
    if run.exitCode == 255 && (← (dir / "bench").pathExists) then
      let direct ← command "./bench" dir #["--assert-level=error"] 30000
      if direct.exitCode == 134 && direct.stdout.isEmpty && direct.stderr.isEmpty then
        return "Executable abort"
  | "guard-negative" | "guard-output" =>
    let diagnostic := if label == "guard-negative" then "disconnection time is negative"
      else "NULL access dereferenced"
    if run.exitCode == 1 && log.contains diagnostic && log.contains "error during elaboration" &&
        !log.contains "GHDL Bug occurred" then
      return if label == "guard-negative" then "Elaboration error" else "Null access"
  | _ => pure ()
  throw (IO.userError (describe run))

/-- The LLVM 6.0.0 parser leaves the mode token unconsumed and does
not parse conditional or selected force statements. -/
private def forceParseFailure (label log : String) : Bool :=
  match label with
  | "force-both" | "force-input-out" => log.contains "unexpected token 'out' in a primary"
  | "force-output" | "force-inout" => log.contains "unexpected token 'in' in a primary"
  | "force-conditional" => log.contains "missing \";\" at end of statement" && log.contains "when true"
  | "force-release-out" => log.contains "missing \";\" at end of statement" && log.contains "release out;"
  | "force-selected" => log.contains "unexpected token 'force' in a primary"
  | _ => false

/-- Known syntax or semantic rejections of valid VHDL-2008 inputs. -/
private def rejectedByGhdl (label log : String) : Bool :=
  !log.contains "GHDL Bug occurred" && match label with
  | "delayedBounds" => log.contains "prefix must denote an array object or type" &&
      log.contains "x'delayed(1 ns)'length" && log.contains "x(4 downto 5)'delayed(1 ns)'length"
  | "namedExtrema" => log.contains "no overloaded function found matching \"minimum\"" &&
      log.contains "minimum(r => 3, l => 7)"
  | "namedReduction" => log.contains "no overloaded function found matching \"maximum\"" &&
      log.contains "maximum(l => a)"
  | "fieldConstraint" => log.contains "index constraints cannot be applied to a record"
  | "namedRange" => log.contains "')' is expected instead of 'range'"
  | "mappedfunc" => log.contains "'return' expected" &&
      log.contains "';' is expected instead of 'generic'"
  | "mappedblock" | "compmap" => log.contains "expression associated before its type"
  | "defaultmap" => log.contains "unexpected token 'default' in a primary"
  | "deferred" => log.contains "full constant declaration must appear in package body"
  | "parts-port" => log.contains "unexpected token 'inertial'"
  | _ => false

/-- Distinguish semantic crashes from translation crashes using a separate
analysis-only invocation. An unrelated failure propagates to the caller. -/
private def analysisIssue (version label : String) (dir : FilePath)
    (out : IO.Process.Output) : IO (Option String) := do
  unless version.startsWith "GHDL 6.0.0 " && out.exitCode == 1 do return none
  if !(out.stderr.contains "GHDL Bug occurred") && forceParseFailure label out.stderr then
    return some "Parser rejection"
  if rejectedByGhdl label out.stderr then return some "Rejected"
  if targetFailure version label out then
    discard <| checkedGhdl dir #["-s", "--std=08", "fixture.vhdl"]
    return some "Compiler crash"
  unless out.stderr.contains "GHDL Bug occurred" do return none
  if ["constrained", "badmap", "funcmap", "wrongfuncmap"].contains label &&
      out.stderr.contains "TYPES.INTERNAL_ERROR : vhdl-sem_assocs.adb:1651" then
    return some "Compiler crash"
  let cause ← match label with
    | "constantExtrema" => pure "TYPES.INTERNAL_ERROR : vhdl-evaluation.adb:2699"
    | "delayedRecord" => pure "sem_selected_name(2): cannot handle IIR_KIND_DELAYED_ATTRIBUTE"
    | "delayedSlice" | "delayedNull" => pure "ADA.ASSERTIONS.ASSERTION_ERROR : no field Parent"
    | "literalAsType" => pure "ADA.ASSERTIONS.ASSERTION_ERROR : no field Subtype_Type_Mark"
    | "typeAsValue" => pure "sem_expression_ov: cannot handle IIR_KIND_SUBTYPE_DEFINITION"
    | "pick" | "mark" => pure "TYPES.INTERNAL_ERROR : vhdl-sem.adb:2423"
    | "guard-elements" | "guard-null-slice" => pure "ADA.ASSERTIONS.ASSERTION_ERROR : no field Named_Entity"
    | _ => return none
  unless out.stderr.contains cause do return none
  let semantic ← ghdl dir #["-s", "--std=08", "fixture.vhdl"]
  unless semantic.exitCode == 2 && semantic.stderr.contains "GHDL Bug occurred" &&
      semantic.stderr.contains cause do throw (IO.userError (describe semantic))
  return some "Compiler crash"

/-- Require a diagnostic or reproduce a documented acceptance of invalid code. -/
private def rejection (version suite label : String) (dir : FilePath)
    (analysis : IO.Process.Output) : IO String := do
  unless ← accepted analysis do return "Rejected"
  if version.startsWith "GHDL 6.0.0 " then
    if suite == "Guards" then return ← guardRejection dir label
    if suite == "Storage" && label == "protected-wait" then
      let run ← checkedGhdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
      if run.stdout.trimAscii.toString.endsWith "(report note): completed" then return "Accepted"
    if ["alias-overlap", "force-member", "force-release-member"].contains label then
      let run ← checkedGhdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
      if run.stdout.trimAscii.toString.endsWith "(report note): completed" then return "Accepted"
  throw (IO.userError "GHDL accepted an invalid design")

/-- Known failures after successful analysis, identified by their exact stage. -/
private def executionIssue (version suite label : String) (run : IO.Process.Output) :
    Option String := do
  guard (version.startsWith "GHDL 6.0.0 " && run.exitCode == 1)
  guard (!(run.stdout ++ run.stderr).contains "GHDL Bug occurred")
  if suite == "Scheduling" then
    if label == "delayedActivity" &&
        run.stdout.contains "@2ns:(assertion failure): unchanged delayed bit lost activity" &&
        run.stdout.contains "simulation failed" then return "Missing activity"
    let log := run.stdout ++ run.stderr
    if label == "delayedEmptyValue" && log.contains "NULL access dereferenced" &&
        log.contains "error during elaboration" then return "Null access"
  if suite == "Force" && run.stdout.contains "simulation failed" then
    let (diagnostic, result) ← match label with
      | "force-driver" => some ("@500ps:(assertion error): premature driver update", "Early driver update")
      | "force-input" => some ("@1ns:(assertion error): input force escaped to parent", "Parent changed")
      | "force-empty" => some ("@2ns:(assertion error): released value replaced by empty resolution",
          "Empty resolution")
      | _ => none
    guard (run.stdout.contains diagnostic)
    return result
  if suite == "Guards" && label == "guard-null" &&
      run.stderr.contains "__ghdl_signal_next_assign_null" &&
      (run.stderr.contains "Undefined symbols" || run.stderr.contains "undefined reference") then
    return "Link failure"
  if suite == "Subprograms" && ["explicitOpen", "missingBinding"].contains label &&
      run.stdout.contains "@1ns:(assertion failure): unbound output changed q to zero" then
    return "Signal changed to zero"
  none

/-- Match a completion witness or the expected failure at its intended stage. -/
private def matchesOutcome (test : Composite.Case) (run : IO.Process.Output) : Bool := Id.run do
  let log := run.stdout ++ run.stderr
  if log.contains "GHDL Bug occurred" then return false
  if test.expected matches .complete then
    let lines := run.stdout.trimAscii.toString.splitOn "\n"
    return run.exitCode == 0 && lines.length == 1 && lines.all (·.endsWith "(report note): completed")
  if run.exitCode != 1 then return false
  match test.expected with
  | .drivers _ diagnostic => return log.contains diagnostic
  | .runtimeDriver _ diagnostic => return log.contains diagnostic && log.contains "simulation failed"
  | .bounds _ | .initialization _ =>
    let initialization := test.expected matches .initialization _
    let bounds := if test.label == "range" then "index (2) out of bounds (0 to 1) at fixture.vhdl:"
      else "bound check failure at fixture.vhdl:"
    return log.contains "error during elaboration" == initialization && log.contains bounds
  | _ => return false

/-- Run the reference compiler only after the independent native check passed. -/
private def reference (version suite : String) (dir : FilePath) (test : Composite.Case)
    (status : String) : IO String := do
  let analysis ← analyze dir
  if let some result ← analysisIssue version test.label dir analysis then return result
  if test.expected matches .reject _ then return ← rejection version suite test.label dir analysis
  unless analysis.exitCode == 0 do throw (IO.userError (describe analysis))
  let run ← ghdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
  if version.startsWith "GHDL 6.0.0 " && suite == "Storage" then
    if test.label == "access-constraint" && matchesOutcome {test with expected := .complete} run then
      return "Completed"
    if test.label == "file-array" && run.exitCode == 1 &&
        run.stdout.contains "@0ms:(assertion error): record length 3\n" &&
        run.stdout.contains "simulation failed" then return "Returned length 3"
  if let some issue := executionIssue version suite test.label run then return issue
  unless matchesOutcome test run do throw (IO.userError (describe run))
  return status

/-- Check the native result before recording the independent GHDL observation.
Return the two outcomes and the expected diagnostic for negative cases. -/
def compareCase (version suite : String) (test : Composite.Case) : IO (String × String × String) :=
  withDesign test.label test.source fun dir => do
    Composite.check test
    let (status, note) := match test.expected with
      | .complete => ("Completed", "")
      | .reject reason => ("Rejected", reason)
      | .initialization reason => ("Initialization error", reason)
      | .bounds reason => ("Bounds error", reason)
      | .drivers reason _ => ("Driver conflict", reason)
      | .runtimeDriver reason _ => ("Driver error", reason)
    return (status, ← reference version suite dir test status, note)

/-- Compare each case independently and record both outcomes in the report. -/
def run (version suite : String) (cases : List Composite.Case) : IO Unit := do
  for test in cases do
    let (status, observed, note) ← compareCase version suite test
    Results.record suite test.label status observed note
  IO.println s!"Checked {cases.length} {suite} cases."

end LeanVHDLTest.Differential.CompositeChecks
