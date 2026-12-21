/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Upstream.Execution

/-!
# Comparing IEEE-SA NUMERIC_STD test cases

The five upstream benches use a VUnit loop to select one named branch.
This adapter keeps the declarations and selected VHDL branch intact,
replacing only the runner with a completion report. It checks the
installed IEEE package against LeanVHDL's implementation. No VUnit
installation or copy of the external sources is needed in the project.
-/

namespace LeanVHDLTest.Differential.Upstream

open System LeanVHDL.ResolvedCore

/-- A named branch of the upstream dispatch loop and its stop policy. -/
private structure NumericTest where
  /-- Original IEEE source path. -/
  path : FilePath
  /-- The argument of the VUnit run predicate. -/
  title : String
  /-- Entity name from the file stem. -/
  top : String
  /-- Standalone source shared by both tools. -/
  design : String
  /-- Assertion level at which the run must stop. -/
  severity : String

/-- Interpret the fixed dispatch structure of the published benches. Refuse
a changed layout instead of silently ignoring tests or truncating a loop. -/
private def branches (path : FilePath) (expected : Nat) : IO (List NumericTest) := do
  let source := (← SourceFile.readText path).replace "\r\n" "\n"
  let top := path.fileStem.getD ""
  let malformed := IO.userError s!"unexpected IEEE testbench layout in {path}"
  let [_, architecture] := source.splitOn s!"architecture t1 of {top} is" | throw malformed
  let [declarations, dispatch] := architecture.splitOn "test_runner_setup(runner, runner_cfg);"
    | throw malformed
  let [_, body] := dispatch.splitOn "while test_suite loop" | throw malformed
  let [cases, _] := body.splitOn "      end if;\n    end loop;" | throw malformed
  let mut entries := #[]
  for branch in (((cases.replace "      elsif run(\"" "      if run(\"").splitOn
      "      if run(\"").drop 1) do
    let [title, statements] := branch.splitOn "\") then\n" | throw malformed
    let design := s!"library ieee; use ieee.numeric_std.all; use ieee.std_logic_1164.all;

entity {top} is
end entity;

architecture t1 of {top} is{declarations.trimAsciiEnd}
{statements}
    report \"completed IEEE case\" severity note;
    wait;
  end process;
end architecture t1;"
    let levels := if title.startsWith "Expected to warn" then ["warning", "error"]
      else if title.startsWith "Expected to fail" then ["error", "failure"] else ["warning"]
    for severity in levels do
      entries := entries.push {path, title, top, design, severity}
  unless entries.size == expected do
    throw (IO.userError s!"{path} expected {expected} configurations, found {entries.size}")
  return entries.toList

/-- Use exactly the same wrapped test for both simulators. -/
private def checkNumeric (test : NumericTest) : IO String :=
  withDesign test.title test.design fun dir =>
    execute dir (dir / "fixture.vhdl") test.path.toString (test.title ++ " @" ++ test.severity)
      test.top "completed IEEE case" false test.severity

/-- VHDL-2008 §16.2.3 permits LENGTH on an array object. The formal
parameter supplies that object without prescribing the result's bounds. -/
private def lengthFunctions := "
  function vector_length (v : signed) return natural is
  begin
    return v'length;
  end function;

  function vector_length (v : unsigned) return natural is
  begin
    return v'length;
  end function;
"

/-- Adapt only the upstream assertions that take LENGTH directly on a
call. Keep object attributes, operations, test data and assertion levels
unchanged. This supplemental experiment has its own report. -/
private def lengthCase (test : NumericTest) : IO (Option NumericTest) := do
  unless test.design.contains ")'length" do return none
  let mut lines := #[]
  for line in test.design.splitOn "\n" do
    if line.contains ")'length" then
      let [before, after] := line.splitOn ")'length"
        | throw (IO.userError s!"unexpected LENGTH assertion in {test.title}")
      let [indent, call] := before.splitOn "assert "
        | throw (IO.userError s!"unexpected LENGTH prefix in {test.title}")
      unless indent.trimAscii.isEmpty && after.startsWith " = 0" do
        throw (IO.userError s!"unexpected LENGTH comparison in {test.title}")
      lines := lines.push (indent ++ "assert vector_length(" ++ call ++ "))" ++ after)
    else lines := lines.push line
  let header := s!"architecture t1 of {test.top} is"
  let design := (String.intercalate "\n" lines.toList).replace header (header ++ lengthFunctions)
  return some {test with design}

/-- Run every named test at the assertion levels selected by upstream run.py.
In the supplemental run, repeat only the affected LENGTH tests. -/
def ieee (root report : FilePath) (adaptLength := false) : IO Unit := do
  let dir ← IO.FS.realPath root
  let mut tests := []
  for i in [1:6], count in [84, 10, 73, 90, 14] do
    tests := tests ++ (← branches (dir / s!"numeric_std_tb{i}.vhdl") count)
  if adaptLength then
    tests ← tests.filterMapM lengthCase
    unless tests.length == 100 do
      throw (IO.userError s!"expected 100 affected LENGTH configurations, found {tests.length}")
  inventory tests report columns checkNumeric 4

end LeanVHDLTest.Differential.Upstream
