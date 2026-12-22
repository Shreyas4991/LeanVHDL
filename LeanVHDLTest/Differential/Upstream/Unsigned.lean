/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Evaluate
import LeanVHDLTest.Differential.Upstream.IEEE

/-!
# IEEE package testbench adapters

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
a stable selector before its start pulse. A delta suffices for absolute clock checks. -/
private def workerDesign (source top : String) (count : Nat) (vector : Option String) : IO (String × List String) := do
  let lines := (source.splitOn "\n").filter (!·.trimAsciiStart.startsWith "--")
  let (_, architecture) ← splitRunner (String.intercalate "\n" lines) s!"end entity {top};"
  let (decls, runner) ← splitRunner architecture "test_runner_setup(runner, runner_cfg);"
  let (loop, workers) ← splitRunner runner "test_runner_cleanup(runner);"
  let (_, body) ← splitRunner loop "while test_suite loop"
  -- Preserve nested arithmetic loops and remove only the VUnit loop.
  let parts := body.splitOn "end loop;"
  unless parts.length ≥ 2 && parts.getLast?.any (·.trimAscii.isEmpty) do
    throw (IO.userError s!"unexpected end of VUnit loop in {top}")
  let dispatch := String.intercalate "end loop;" parts.dropLast
  -- VUnit normally restarts this bench for each case. Re-arm the final
  -- worker so consecutive string conversion cases each receive an event.
  let dispatch := if top == "test_fphdlbase" then
      dispatch.replace "wait until fromstrtest_done;"
        "wait until fromstrtest_done; start_fromstrtest <= false;"
    else if top == "test_string" then
      dispatch.replace "wait until readtest_done;" "wait until readtest_done; start_readtest <= false;"
    else if top == "test_new1164" then
      dispatch.replace "wait until questionequ_done;" "wait until questionequ_done; start_qestionequ <= false;"
    else dispatch
  let workers ← if top == "test_string" then do
      let (before, after) ← splitRunner workers "readtest_done <= true;\n    wait;"
      pure (before ++ "readtest_done <= true; wait for 0 ns; readtest_done <= false;" ++ after)
    else if top == "test_new1164" then do
      let (before, after) ← splitRunner workers "questionequ_done <= true;"
      pure (before ++ "questionequ_done <= true; wait for 0 ns; questionequ_done <= false;" ++ after)
    else pure workers
  let names ← ((dispatch.splitOn "run(\"").drop 1).mapM fun part => do
    let name :: _ :: _ := part.splitOn "\")" | throw (IO.userError "invalid VUnit case name")
    return name
  unless names.length == count && names.eraseDups.length == count do
    throw (IO.userError s!"{top} expected {count} distinct cases")
  let math := top == "REAL_TESTS" || top == "COMPLEX_TESTS"
  let arch := if math then "ARCH" else if top == "test_reduce" then "test" else "testbench"
  let header := s!"architecture {arch} of {top} is"
  unless decls.contains header do throw (IO.userError s!"missing architecture header in {top}")
  let selector := "\n  signal selected_test : integer := 0;"
  let helpers := match vector with
    | none => selector
    | some vector => selector ++ s!"

  function vector_length(v : {vector}) return natural is
  begin
    return v'length;
  end function;"
  let entity := if math then
      "library ieee; use ieee.math_real.all; use std.textio.all;" ++
      (if top == "COMPLEX_TESTS" then " use ieee.math_complex.all;" else "") ++
      s!"\n\nentity {top} is\n  generic (FULL_RESULTS : boolean := false);\nend entity;\n\n"
    else s!"entity {top} is\nend entity;\n\n"
  -- TEST_BMINMAX checks edges at absolute times starting at 2 ns.
  -- Advance the selector by a delta without moving that clock origin.
  let delay := if top == "test_bminmax" then 0 else 1
  let mut code := entity ++ decls.replace header (header ++ helpers) ++
    s!"for k in 1 to {count} loop
      selected_test <= k;
      wait for {delay} ns;
      report \"case \" & integer'image(k);
{dispatch}
    end loop;
    report \"completed\";
    wait;
{workers}"
  for name in names, i in [1:count+1] do
    code := code.replace s!"run(\"{name}\")" s!"(selected_test = {i})"
    code := code.replace s!"running_test_case = \"{name}\"" s!"selected_test = {i} "
  if code.contains "running_test_case" || code.contains "run(\"" then
    throw (IO.userError s!"{top} contains an unmapped VUnit case")
  if math then
    -- Replace VUnit reporting only. Keep the upstream accuracy thresholds.
    for condition in ["WORST_ACCURACY >= 6", "WORST_RELATIVE_ACCURACY <= REQUIRED_ACCURACY"] do
      code := code.replace s!"check_relation({condition}, result(\"for \" & FUNC_NAME));"
        s!"assert {condition} report FUNC_NAME severity failure;"
    code := code.replace "check_equal(FAIL_COUNT, 0, result(\"for FAIL_COUNT\"));"
      "assert FAIL_COUNT = 0 report \"FAIL_COUNT\" severity failure;"
  let design ← if vector.isSome then adaptLengthAssertions top code else pure code
  return (design, names)

/-- The shift and binary128 benches run one process without a VUnit
selection loop. Preserve all nested loops and worker handshakes. -/
private def singleDesign (source top : String) : IO String := do
  let (_, architecture) ← splitRunner source s!"end entity {top};"
  let (before, body) ← splitRunner architecture "test_runner_setup(runner, runner_cfg);"
  let (tests, after) ← splitRunner body "test_runner_cleanup(runner);"
  return s!"entity {top} is\nend entity;\n" ++ before ++
    "wait for 1 ns;\n    report \"case 1\";" ++ tests ++ "report \"completed\";" ++ after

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
private def checkWorkers (top source : String) (names : List String) (errors : Nat) : IO Unit :=
  withDesign top source fun dir => do
    let count := names.length
    let file ← IO.ofExcept (SourceFile.ofText "fixture.vhdl" source)
    let trace ← IO.ofExcept (LeanVHDL.trace file.tree (limits := {maxStatements := 5000000}))
    let notes := trace.messages.filter (·.severity == .note)
    let expected := (List.range count).map (fun i => s!"case {i+1}") ++
      (if top == "REAL_TESTS" then ["MATH_REAL test completed"] else []) ++ ["completed"]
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
    for name in names do Results.matched top name "Completed"
    IO.println s!"{top} matched GHDL on {count} {if count == 1 then "case" else "cases"} and {messages.size} messages."


/-- The logic benches intentionally compare a don't-care in four ordering predicates. -/
def ieeeUnsigned (root : FilePath) : IO Unit := do
  for (top, count, errors) in [("test_nbuns", 18, 0), ("test_nuns", 43, 4),
      ("test_nuns_su", 43, 4)] do
    let vector := if top == "test_nbuns" then "bit_vector" else "std_ulogic_vector"
    let (source, names) ← workerDesign (← IO.FS.readFile (root / s!"{top}.vhdl")) top count (some vector)
    checkWorkers top source names errors

/-- Run all three workers in the IEEE truncating, wrapping instance. -/
def ieeeFixed (root : FilePath) : IO Unit := do
  let packageSource ← IO.FS.readFile (root / "fixed_noround_pkg.vhdl")
  let bench ← IO.FS.readFile (root / "test_fixed_nr.vhdl")
  let (source, names) ← workerDesign bench "test_fixed_nr" 3 none
  checkWorkers "test_fixed_nr" (packageSource ++ "\n" ++ source) names 0
  let source ← IO.FS.readFile (root / "test_fixed2.vhdl")
  let (worker, names) ← workerDesign source "test_fixed2" 95 none
  checkWorkers "test_fixed2" worker names 18

/-- Compare the original binary128 assertions, then the five custom
format workers, four fixed/float conversion workers and the 14 groups
of the negative-rounding instance. The binary32 and base benches also
exercise recovery after deliberate bad inputs. -/
def ieeeFloat (root : FilePath) : IO Unit := do
  let source ← IO.FS.readFile (root / "test_fphdl128.vhdl")
  let design ← singleDesign source "test_fphdl128"
  checkWorkers "test_fphdl128" design ["binary128"] 0
  for (top, count, errors) in [("test_fphdl16", 5, 0), ("test_fpfixed", 4, 0),
      ("test_fphdl", 14, 0), ("test_fp32", 39, 12), ("test_fphdlbase", 86, 82),
      ("test_fphdl64", 20, 0)] do
    let bench ← IO.FS.readFile (root / s!"{top}.vhdl")
    let (worker, names) ← workerDesign bench top count none
    let dependencies ← if top == "test_fphdl16" then
        IO.FS.readFile (root / "float_noround_pkg.vhdl")
      else if top == "test_fphdl" then
        IO.FS.readFile (root / "float_roundneg_pkg.vhdl")
      else pure ""
    checkWorkers top (dependencies ++ "\n" ++ worker) names errors

/-- Run every active IEEE real and complex test using its own accuracy criterion. -/
def ieeeMath (root : FilePath) : IO Unit := do
  for (top, count) in [("REAL_TESTS", 31), ("COMPLEX_TESTS", 58)] do
    let bench ← IO.FS.readFile (root / s!"{top.toLower}.vhdl")
    let (source, names) ← workerDesign bench top count none
    checkWorkers top source names 0

/-- The extra benches measure coverage, including constructs that fail
before the first worker starts. Require GHDL to reach every group and
compare all diagnostics when LeanVHDL produces a trace. -/
private def measure (top label source : String) (count : Nat) : IO Unit :=
  withDesign top source fun dir => do
    discard (checkedGhdl dir #["-a", "--std=08", "fixture.vhdl"])
    discard (checkedGhdl dir #["-e", "--std=08", top])
    let output ← checkedGhdl dir #["-r", "--std=08", top, "--assert-level=failure"]
    let reference ← workerMessages (output.stdout ++ output.stderr)
    let markers := (List.range count).map (fun i => s!"case {i+1}") ++ ["completed"]
    let collect := fun (lines : Array String) => lines.toList.filterMap fun line =>
      match line.splitOn ":(report note): " with
      | [_, text] => if text.startsWith "case " || text == "completed" then some text else none
      | _ => none
    unless collect reference == markers do
      throw (IO.userError s!"GHDL did not reach all {count} groups of {label}")
    let completed := s!"Completed {count}"
    let record := fun (status detail : String) => do
      Results.record "exploratory" label status completed detail
      IO.println s!"{label} {status}. {detail}"
      (← IO.getStdout).flush
    let file ← IO.ofExcept (SourceFile.ofText "fixture.vhdl" source)
    match LeanVHDL.trace file.tree (limits := {maxStatements := 5000000}) with
    | .error message =>
      let detail := ((message.splitOn "\n").headD message).trimAscii.toString
      let line := ((detail.splitOn ":")[1]?.bind String.toNat?).bind fun n =>
        (source.splitOn "\n")[n-1]?
      let snippet := line.map fun l => (l.trimAscii.toString.take 140).toString
      record "Blocked" (detail ++ (snippet.map (" — " ++ ·)).getD "")
    | .ok trace =>
      let mut lines := #[]
      for m in trace.messages do
        let ns := m.instant.timeFs / 1000000
        let instant := if ns * 1000000 != m.instant.timeFs then s!"{m.instant.timeFs}fs"
          else if ns == 0 then "0ms" else s!"{ns}ns"
        lines := lines.push s!"{instant}:({m.kind} {m.severity}): {m.text}"
      if let some failed := trace.messages.find? (·.severity == .failure) then
        record "Failure" s!"{failed.instant.timeFs} fs. {failed.text}"
      else if collect lines != markers then
        record "Incomplete" s!"Received {((collect lines).length)} of {markers.length} markers."
      else if lines != reference then
        let first := (List.range (max lines.size reference.size)).find? fun i => lines[i]? != reference[i]?
        let i := first.getD 0
        record "Different messages" s!"Message {i+1}. LeanVHDL {lines[i]?.getD "(absent)"}. GHDL {reference[i]?.getD "(absent)"}."
      else
        record completed s!"All {lines.size} messages matched."

/-- Run every bench still outside the strict comparison sets. The extra
FIXED3 probe omits the file process and restricts dispatch to its first
23 cases. Keep the measurement of the entire design alongside it. -/
def exploratory (root : FilePath) (only : Option String := none) : IO Unit := do
  let benches := [("test_reduce", 2), ("test_reduce_pack", 6), ("test_breduce_pack", 6),
      ("test_logical", 15), ("test_new1164", 10), ("test_bstring", 10), ("test_string", 9),
      ("test_bminmax", 10), ("test_minmax", 46), ("test_fixed", 167), ("test_fixed3", 68)]
  if only.all (· == "test_shift") then
    let shift ← singleDesign (← IO.FS.readFile (root / "test_shift.vhdl")) "test_shift"
    measure "test_shift" "test_shift" shift 1
  else if !benches.any (fun entry => some entry.1 == only) then
    throw (IO.userError s!"unknown IEEE coverage bench {only.getD ""}")
  for (top, count) in benches do
    if only.any (· != top) then continue
    let bench ← IO.FS.readFile (root / s!"{top}.vhdl")
    let (source, _) ← workerDesign bench top count none
    measure top top source count
    if top == "test_fixed3" then
      let (before, io) ← splitRunner source "fileio : process"
      let (_, after) ← splitRunner io "end process fileio;"
      let (start, rest) ← splitRunner before "for k in 1 to 68 loop"
      unless rest.contains "elsif (selected_test = 24)" && rest.contains "start_fileiotest" do
        throw (IO.userError "unexpected test_fixed3 file dispatch")
      measure top "test_fixed3 (groups 1–23 without fileio)" (start ++ "for k in 1 to 23 loop" ++ rest ++ after) 23

end LeanVHDLTest.Differential.Upstream
