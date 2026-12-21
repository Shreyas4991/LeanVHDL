/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.NumericMessages
import LeanVHDLTest.Standard.Math

/-!
# Comparing IEEE math operations with GHDL

The two simulators execute identical assertions with explicit accuracy
bounds for the elementary functions. Seed values, scaled samples,
diagnostic text, severity and report times must agree exactly.
-/

namespace LeanVHDLTest.Differential.MathPackages

/-- GHDL 6.0.0 uses the guideline body's NOTE for EXP overflow. Verify the
exact discrepancy and require both implementations to continue with REAL'HIGH. -/
private def checkOverflow : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace MathTests.overflow)
  let [issue, done] := trace.messages.toList | throw (IO.userError "missing EXP messages")
  unless issue.kind == .assertion && issue.severity == .error && issue.instant.timeFs == 0 &&
      issue.text == "X > LOG(REAL'HIGH) in EXP(X)" && done.text == "completed" do
    throw (IO.userError "unexpected LeanVHDL EXP result")
  withDesign "exp-overflow" MathTests.overflow.source fun dir => do
    discard (checkedGhdl dir #["-a", "--std=08", "fixture.vhdl"])
    discard (checkedGhdl dir #["-e", "--std=08", "bench"])
    let result ← checkedGhdl dir #["-r", "--std=08", "bench", "--assert-level=failure"]
    let lines := ((result.stdout ++ result.stderr).replace "\r\n" "\n").splitOn "\n"
    let [first, last] := lines.filter (!·.isEmpty) | throw (IO.userError (describe result))
    unless last.endsWith ":@0ms:(report note): completed" do throw (IO.userError (describe result))
    if first.endsWith s!":@0ms:(assertion note): {issue.text}" then
      Results.record "math" "exp-overflow" "Error" "Note" "Both return REAL'HIGH."
      IO.println "EXP overflow returned REAL'HIGH in both tools. GHDL used note and LeanVHDL used error."
    else if first.endsWith s!":@0ms:(assertion error): {issue.text}" then
      Results.matched "math" "exp-overflow" "Error" "Both return REAL'HIGH."
    else
      throw (IO.userError (describe result))

/-- Compare every native bench and reject missing diagnostics. -/
def run : IO Unit := do
  checkOverflow
  for (name, tree, expected, errors) in MathTests.cases do
    checkNumericMessages "math" name tree.source (expected.length + 1) (errors > 0)

end LeanVHDLTest.Differential.MathPackages
