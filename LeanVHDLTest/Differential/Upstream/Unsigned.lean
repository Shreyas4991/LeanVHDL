/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Evaluate
import LeanVHDLTest.Differential.Upstream.IEEE

/-!
# IEEE unsigned vector and fixed-point package comparisons

The upstream benches dispatch named VUnit tests to VHDL worker
processes. A local selector drives the same handshakes in source order.
The checks retain all assertions and compare the time, statement kind,
severity and text of every message, including the deliberate errors.
-/

namespace LeanVHDLTest.Differential.Upstream

open System LeanVHDL.ResolvedCore

/-- Fail on a missing or duplicated delimiter if upstream changes the runner. -/
private def splitRunner (source delimiter : String) : IO (String × String) := do
  let [left, right] := source.splitOn delimiter
    | throw (IO.userError s!"expected exactly one occurrence of '{delimiter}'")
  return (left, right)

/-- Select each active test once. A one-nanosecond gap gives each worker
a stable selector before its start pulse and makes reports attributable. -/
private def workerDesign (source top : String) (count : Nat) (vector : Option String) : IO String := do
  let lines := (source.splitOn "\n").filter (!·.trimAsciiStart.startsWith "--")
  let (_, architecture) ← splitRunner (String.intercalate "\n" lines) s!"end entity {top};"
  let (decls, runner) ← splitRunner architecture "test_runner_setup(runner, runner_cfg);"
  let (loop, workers) ← splitRunner runner "test_runner_cleanup(runner);"
  let (_, body) ← splitRunner loop "while test_suite loop"
  let (dispatch, _) ← splitRunner body "end loop;"
  let names ← ((dispatch.splitOn "run(\"").drop 1).mapM fun part => do
    let name :: _ :: _ := part.splitOn "\")" | throw (IO.userError "invalid VUnit case name")
    return name
  unless names.length == count && names.eraseDups.length == count do
    throw (IO.userError s!"{top} expected {count} distinct cases")
  let header := s!"architecture testbench of {top} is"
  let selector := "\n  signal selected_test : integer := 0;"
  let helpers := match vector with
    | none => selector
    | some vector => selector ++ s!"

  function vector_length(v : {vector}) return natural is
  begin
    return v'length;
  end function;"
  let mut code := s!"entity {top} is\nend entity;\n\n" ++ decls.replace header (header ++ helpers) ++
    s!"for k in 1 to {count} loop
      selected_test <= k;
      wait for 1 ns;
      report \"case \" & integer'image(k);
{dispatch}
    end loop;
    report \"completed\";
{workers}"
  for name in names, i in [1:count+1] do
    code := code.replace s!"run(\"{name}\")" s!"(selected_test = {i})"
    code := code.replace s!"running_test_case = \"{name}\"" s!"selected_test = {i} "
  if code.contains "running_test_case" || code.contains "run(\"" then
    throw (IO.userError s!"{top} contains an unmapped VUnit case")
  if vector.isSome then adaptLengthAssertions top code else pure code

/-- Discard source locations only. GHDL reports these tests at integral nanoseconds. -/
private def workerMessages (output : String) : IO (Array String) := do
  let mut messages := #[]
  for line in (output.replace "\r\n" "\n").splitOn "\n" do
    if line.isEmpty then continue
    let [_, message] := line.splitOn ":@"
      | throw (IO.userError s!"unexpected GHDL output {line}")
    messages := messages.push message
  return messages

/-- Compare every worker run and require the expected completion and error counts. -/
private def checkWorkers (top source : String) (count errors : Nat) : IO Unit :=
  withDesign top source fun dir => do
    let file ← IO.ofExcept (SourceFile.ofText "fixture.vhdl" source)
    let trace ← IO.ofExcept (LeanVHDL.trace file.tree (limits := {maxStatements := 5000000}))
    let notes := trace.messages.filter (·.severity == .note)
    let expected := (List.range count).map (fun i => s!"case {i+1}") ++ ["completed"]
    unless notes.toList.map (·.text) == expected &&
        (trace.messages.filter (·.severity == .error)).size == errors &&
        !trace.messages.any (·.severity == .failure) do
      throw (IO.userError s!"incomplete run or unexpected diagnostics in {top}")
    discard (checkedGhdl dir #["-a", "--std=08", "fixture.vhdl"])
    discard (checkedGhdl dir #["-e", "--std=08", top])
    let result ← checkedGhdl dir #["-r", "--std=08", top, "--assert-level=failure"]
    let messages ← workerMessages (result.stdout ++ result.stderr)
    unless messages.size == trace.messages.size do
      throw (IO.userError s!"{trace.messages.size} messages, GHDL produced {messages.size}")
    for m in trace.messages, reference in messages do
      let ns := m.instant.timeFs / 1000000
      let line := s!"{ns}ns:({m.kind} {m.severity}): {m.text}"
      unless ns * 1000000 == m.instant.timeFs && line == reference do
        throw (IO.userError s!"LeanVHDL {line}, GHDL {reference}")
    IO.println s!"{top} matched GHDL on {count} cases and {messages.size} messages."


/-- The logic benches intentionally compare a don't-care in four ordering predicates. -/
def ieeeUnsigned (root : FilePath) : IO Unit := do
  for (top, count, errors) in [("test_nbuns", 18, 0), ("test_nuns", 43, 4),
      ("test_nuns_su", 43, 4)] do
    let vector := if top == "test_nbuns" then "bit_vector" else "std_ulogic_vector"
    let source ← workerDesign (← IO.FS.readFile (root / s!"{top}.vhdl")) top count (some vector)
    checkWorkers top source count errors

/-- Run all three workers in the IEEE truncating, wrapping instance.
This bench imports MATH_REAL but uses none of its declarations. -/
def ieeeFixed (root : FilePath) : IO Unit := do
  let packageSource ← IO.FS.readFile (root / "fixed_noround_pkg.vhdl")
  let bench ← IO.FS.readFile (root / "test_fixed_nr.vhdl")
  let (before, after) ← splitRunner bench "use ieee.math_real.all;"
  let source ← workerDesign (before ++ after) "test_fixed_nr" 3 none
  checkWorkers "test_fixed_nr" (packageSource ++ "\n" ++ source) 3 0

end LeanVHDLTest.Differential.Upstream
