/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Shared checks for composite values and assignments

Each design has an independent outcome. Tests distinguish a diagnostic
during analysis from a bounds failure after successful elaboration and
require a final report from every successful simulation.
-/

namespace LeanVHDLTest.Composite

open LeanVHDL LeanVHDL.ResolvedCore

/-- Identify the stage and diagnostic required from a composite bench. -/
inductive Outcome where
  /-- All assertions succeed and the process reaches its last statement. -/
  | complete
  /-- Analysis must reject this specific misuse of a composite. -/
  | reject (reason : String)
  /-- Initialization fails before the first simulation cycle. -/
  | initialization (reason : String)
  /-- A driver conflict detected after elaborating all processes. -/
  | drivers (reason reference : String)
  /-- Driver state makes a read or a resolution operation illegal during simulation. -/
  | runtimeDriver (reason reference : String)
  /-- An executed assignment violates its bounds or shape constraint. -/
  | bounds (reason : String)

/-- A self-contained source shared by the native and GHDL runners. -/
structure Case where
  /-- Descriptive name used in failure messages. -/
  label : String
  /-- A complete design with top entity `bench`. -/
  source : String
  /-- Expected outcome under ordinary VHDL-2008 analysis and simulation. -/
  expected : Outcome
  /-- Require a specific diagnostic code when the distinction matters. -/
  expectedCode : Option ErrorCode := none

/-- Include an explicit completion report after every successful check. -/
def design (label declarations concurrent statements : String)
    (header := "") (expected := Outcome.complete) : Case :=
  let prelude := if header.isEmpty then "" else header ++ "\n\n"
  {label, expected, source := prelude ++ s!"entity bench is
end entity;

architecture sim of bench is
    {declarations}
begin
    {concurrent}

  process
  begin
    {statements}
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Build a process with a final report to detect premature termination. -/
def bench (label declarations statements : String) (expected := Outcome.complete) : Case :=
  {label, expected, source := s!"entity bench is
end entity;

architecture sim of bench is
begin
  process
    {declarations}
  begin
    {statements}
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Require a source diagnostic and rule out unrelated failures. -/
private def requireError (test : Case) (errors : Diagnostics) (reason : String) : IO Unit := do
  let matchesCode := fun code => match test.expectedCode with
    | some expected => code == expected
    | none => [.typeMismatch, .unresolvedName, .duplicate, .invalidDriver, .invalidPortMap].contains code
  unless errors.any (fun e => e.origin.span.isSome && e.message.contains reason &&
      matchesCode e.code) do
    throw (IO.userError s!"{test.label}: {repr errors}")

/-- Check each stage independently so a rejected program cannot pass by failing to parse. -/
def check (test : Case) : IO Unit := do
  let file ← IO.ofExcept (SourceFile.ofText "fixture.vhdl" test.source)
  let program ← match Semantic.Concurrent.analyzeFiles [file] with
    | .error errors =>
      if let .reject reason := test.expected then return ← requireError test errors reason
      throw (IO.userError (SourceFile.formatDiagnostics [file] test.label errors))
    | .ok program => pure program
  if let .reject reason := test.expected then
    throw (IO.userError s!"{test.label}: expected analysis error containing {reason}")
  let design ← match Semantic.Concurrent.elaborateProgram program {entity := "bench"} with
    | .error errors =>
      if let .drivers reason _ := test.expected then return ← requireError test errors reason
      if let .initialization reason := test.expected then return ← requireError test errors reason
      throw (IO.userError (SourceFile.formatDiagnostics [file] test.label errors))
    | .ok design => pure design
  if test.expected matches .initialization _ | .drivers .. then
    throw (IO.userError s!"{test.label}: expected an initialization error")
  match Simulation.run design, test.expected with
  | .error errors, .bounds reason | .error errors, .runtimeDriver reason _ => requireError test errors reason
  | .error errors, _ => throw (IO.userError (SourceFile.formatDiagnostics [file] test.label errors))
  | .ok trace, .complete =>
    unless !trace.hasErrors && trace.messages.map (·.text) == #["completed"] do
      throw (IO.userError s!"{test.label}: {repr trace.messages}")
  | .ok _, _ => throw (IO.userError s!"{test.label}: expected a bounds error")

end LeanVHDLTest.Composite
