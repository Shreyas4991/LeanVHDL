/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Numeric
import LeanVHDLTest.Simulation.Aggregates
import LeanVHDLTest.Simulation.Arrays
import LeanVHDLTest.Simulation.Generics
import LeanVHDLTest.Simulation.Subprograms
import LeanVHDLTest.Simulation.Records
import LeanVHDLTest.Simulation.Signals
import LeanVHDLTest.Standard.Conformance
import LeanVHDLTest.Upstream.Semantics

/-!
# Comparing VHDL-2008 boundary cases and operand sweeps

The small benches have independent expected results in the native suite.
The larger benches enumerate finite operand domains and compare complete
TEXTIO records and numeric diagnostics across the two simulators. A row
count check detects a truncated sweep even if both outputs agree.
-/

namespace LeanVHDLTest.Differential.Audit

open LeanVHDLTest.Conformance

/-- Exact GHDL 6.0.0 records for the deviations in VHDL2008StandardVsGHDL.md.
A change to any other field, including the unconsumed input, fails the comparison. -/
private def observed : String → Option (List String)
  | "literal" => some ["0 ns0.000002 ns-0.000002 ns0.000001 ns"]
  | "expiryChange" => some [
    "falsefalsetruetrue", "truetruefalsefalse", "falsefalsefalsefalse", "truetruetruetrue",
    "falsefalsetruetrue", "falsefalsetruetrue", "falsefalsetruetrue"]
  | "expiryRepeat" => some [
    "falsefalsetruetrue", "truetruefalsefalse", "falsefalsefalsefalse", "truefalsetruetrue",
    "falsefalsetruetrue", "falsefalsetruetrue", "falsefalsetruetrue"]
  | "integerRead" => some [
    "true1|_003", "true10|E2", "true2|#101#", "true16|#FF#", "true1|", "true4|",
    "true-1|", "true1|", "false|", "true5| 6",
    "true2|E-3", "true11|e+", "true-12|__3"]
  | "timeRead" => some [
    "true0.1 ns|", "true0.12 ns|", "true-893488147419.103232 ns|", "false|2ns", "true0 ns|",
    "true100 ns|", "false| 10_000 fs", "true0.000001 ns|x", "false|1 ns1", "false|fs",
    "false|-us", "true0.001 ns|", "true0.000001 ns|", "true-0.000001 ns|", "true10 ns|",
    "true1.1 ns| 2 ns"]
  | "bitRead" => some ["false|10_001", "true10101|!", "false|1__0101"]
  | "realRead" => some [
    "false|1_0.3", "true1.2000|_3", "true100.0000|", "false|2#1.1#", "true120.0000|",
    "false|+.6", "true1500.0000|!"]
  | _ => none

/-- Check the same records as the native regression. Only one specific package
bounds failure can replace a normal exit, and only on the affected release. -/
private def compareCase (version : String) (test : Case) : IO Unit := do
  let label := test.label
  if (observed label).isNone && label != "remWide" then
    return ← Numeric.compareBench (suite := "Audit") version label test.tree test.input (some test.expected.length)
  withDesign label test.tree.source fun dir => do
    let analysis ← analyze dir
    unless analysis.exitCode == 0 do throw (IO.userError (describe analysis))
    let result ← command "ghdl" dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
      60000 (String.join (test.input.map (· ++ "\n")))
    let known := version.startsWith "GHDL 6.0.0 "
    if result.exitCode != 0 then
      let log := result.stdout ++ result.stderr
      if known && label == "remWide" && result.exitCode == 1 &&
          log.contains "bound check failure at " && log.contains "numeric_std-body.vhdl:909" then
        Results.record "Conformance" label (String.join test.expected) "Bounds failure"
        IO.println "Known difference in remWide. GHDL fails the length check in NUMERIC_STD A.30."
        return
      throw (IO.userError (describe result))
    let output := result.stdout.replace "\r\n" "\n"
    unless output.endsWith "\n" do throw (IO.userError s!"{label} incomplete GHDL output")
    let rows := (output.splitOn "\n").dropLast
    if rows == test.expected then
      IO.println s!"Checked {label} with {rows.length} records."
    else if known && observed label == some rows then
      for actual in rows, expected in test.expected, i in [:rows.length] do
        if actual != expected then
          IO.println s!"Known difference in {label} row {i+1}. LeanVHDL {expected}, GHDL {actual}"
    else
      throw (IO.userError s!"{label} expected {test.expected}, GHDL produced {rows}")

    for actual in rows, expected in test.expected, i in [:rows.length] do
      let input := test.input[i]?.map (fun value => "Input " ++ value) |>.getD ""
      Results.record "Conformance" s!"{label} {i+1}" expected actual input

/-- Emit one delimited record per operand tuple so a width change cannot
be masked by the adjacent result. Each outer iteration advances time. -/
private def sweep (version label : String) (count : Nat) (declarations loops : String)
    (fields : List String) (expectedErrors : Nat := 0) (bit : Bool := false) : IO Unit := do
  let writes := String.intercalate "\n        write(row, string'(\"|\"));\n"
    (fields.map fun value => s!"        write(row, {value});")
  let packages := if bit then "use ieee.numeric_bit.all;"
    else "use ieee.std_logic_1164.all; use ieee.numeric_std.all;"
  let label := if bit then "bit-" ++ label else label
  let tree ← parseBench s!"library ieee; {packages} use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable row : line;
    {declarations}
  begin
    {loops}
{writes}
        writeline(output, row);
      end loop;
      wait for 1 ns;
    end loop;
    wait;
  end process;
end architecture;"
  Numeric.compareBench (suite := "Audit") version label tree (rowCount := some count) (expectedErrors := expectedErrors)

/-- Cross every pair of bit patterns except a zero divisor. Use opposite
directions and include one-bit signed operands. -/
private def mixedWidths (version kind : String) (m n : Nat) (bit : Bool) : IO Unit := do
  let left := 2 ^ m
  let right := 2 ^ n - 1
  sweep version s!"{kind}-{m}x{n}" (left * right)
    s!"variable a : {kind}(1 to {m});
    variable b : {kind}({n-1} downto 0);"
    s!"for i in 0 to {left-1} loop
      a := {kind}(to_unsigned(i, {m}));
      for j in 1 to {right} loop
        b := {kind}(to_unsigned(j, {n}));"
    ["a + b", "a - b", "a * b", "a / b", "a mod b", "a rem b", "minimum(a,b)",
     "maximum(a,b)", "a < b", "a = b", "a ?= b", "a ?> b"] (bit := bit)

/-- Exercise counts on both sides of zero, including counts beyond the width. -/
private def shifts (version kind : String) (bit : Bool) : IO Unit :=
  sweep version (kind ++ "-shifts") (32 * 19) s!"variable a : {kind}(1 to 5);"
    s!"for i in 0 to 31 loop
      a := {kind}(to_unsigned(i, 5));
      for j in -9 to 9 loop"
    ["a sll j", "a srl j", "a sla j", "a sra j", "a rol j", "a ror j",
     "resize(a, abs j)", "shift_left(a, abs j)", "shift_right(a, abs j)"] (bit := bit)

/-- Compare scalar overloads in both operand orders. Split the wide unsigned
range so the isolated A.30 bounds failure cannot hide other comparisons. -/
private def scalars (version kind : String) (lo hi : Int) (bit : Bool) : IO Unit := do
  let remainder := if !bit && kind == "unsigned" && lo > 15 then [] else ["j rem a"]
  sweep version s!"{kind}-scalar-{lo}-{hi}" (15 * (hi - lo + 1).toNat)
    s!"variable a : {kind}(3 downto 0);"
    s!"for i in 1 to 15 loop
      a := {kind}(to_unsigned(i, 4));
      for j in {lo} to {hi} loop"
    (["a + j", "a - j", "j - a", "j * a", "a / j", "j / a", "a mod j",
      "j mod a", "a rem j"] ++ remainder ++ ["a < j", "j >= a", "a = j",
      "minimum(a, j)", "maximum(j, a)"]) (bit := bit)

/-- Place all nine logic states into otherwise nonzero operands. This distinguishes
weak binary inputs from metavalues and exercises both ordinary and matching relations. -/
private def levels (version kind : String) : IO Unit := do
  let numeric := if kind == "std_logic_vector" then [] else
    ["a + b", "a - b", "a * b", "a / b", "a mod b", "a rem b", "minimum(a,b)",
     "maximum(a,b)", "a ?= b", "a ?/= b", "a ?> b", "a ?<= b", "std_match(a,b)",
     "find_leftmost(a, states(j))", "find_rightmost(a, states(j))", "to_integer(a)"]
  -- Each ordered matching operator reports an error for the 17 pairs
  -- containing a don't-care. The package continues and returns X.
  let errors := if numeric.isEmpty then 0 else 2 * 17
  sweep version (kind ++ "-levels") 81
    s!"variable a, b : {kind}(3 downto 0) := \"1001\";
    variable states : std_ulogic_vector(0 to 8) := \"UX01ZWLH-\";"
    "for i in 0 to 8 loop
      a(2) := states(i);
      for j in 0 to 8 loop
        b(2) := states(j);"
    (numeric ++ ["a < b", "a = b", "a /= b", "a and b", "a or b", "a xor b", "to_01(a, '-')",
      "to_x01(a)", "to_x01z(a)", "to_ux01(a)", "to_ostring(a)", "to_hstring(a)",
      "and a", "nor a", "xor a", "xnor a", "is_x(a)"]) errors

/-- The package distinguishes the diagnostic for null operands from that
for unknown levels. Compare both the results and every warning. -/
private def nullOperands (version kind : String) (bit : Bool) : IO Unit := do
  let packages := if bit then "use ieee.numeric_bit.all;"
    else "use ieee.std_logic_1164.all; use ieee.numeric_std.all;"
  let matchCall := if bit then "" else "write(row, std_match(a,b));"
  let normalize := if bit then "" else "write(row, to_01(a));"
  let tree ← parseBench s!"library ieee; {packages} use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable row : line;
    variable a : {kind}(0 downto 1);
    variable b : {kind}(1 downto 0) := \"01\";
  begin
    {matchCall}
    write(row, a = b);
    write(row, a /= b);
    write(row, a < b);
    write(row, a <= b);
    write(row, a > b);
    write(row, a >= b);
    write(row, a ?= b);
    write(row, a ?/= b);
    write(row, a ?> b);
    write(row, a ?<= b);
    {normalize}
    write(row, to_integer(a));
    writeline(output, row);
    wait;
  end process;
end architecture;"
  let label := if bit then "bit-" ++ kind else kind
  Numeric.compareBench (suite := "Audit") version (label ++ "-null") tree (rowCount := some 1)

/-- Check the reduced tc1735 assertion. Only the known parser rejection
is accepted as a difference. A fixed compiler must produce one note. -/
private def booleanPrefix (version : String) : IO Unit := do
  LeanVHDLTest.Upstream.Semantics.checkBooleanPrefix
  withDesign "booleanPrefix" LeanVHDLTest.Upstream.Semantics.booleanPrefix.source fun dir => do
    let analysis ← analyze dir
    if analysis.exitCode != 0 then
      if version.startsWith "GHDL 6.0.0 " && analysis.exitCode == 1 &&
          analysis.stderr.contains "unexpected token 'boolean' in a primary" &&
          !analysis.stderr.contains "GHDL Bug occurred" then
        Results.record "Audit" "booleanPrefix" "Completed" "Rejected"
        IO.println "Known difference in booleanPrefix. GHDL reads BOOLEAN as a PSL keyword."
        return
      throw (IO.userError (describe analysis))
    let result ← ghdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
    let lines := (result.stdout.splitOn "\n").filter (!·.isEmpty)
    unless result.exitCode == 0 && lines.length == 1 &&
        lines.all (·.endsWith "(assertion note): initial left") do
      throw (IO.userError (describe result))
    Results.matched "Audit" "booleanPrefix" "Completed"
    IO.println "Checked booleanPrefix. One assertion note."

/-- Use ordinary simulation for array errors so an analyzer warning cannot
satisfy a runtime test. Check the two GHDL 6.0.0 exceptions by fixture
and exact observation. A repaired compiler must execute the original checks. -/
private def arrays (version : String) : IO Unit := do
  for test in ArrayTests.cases do
    withDesign test.label test.source fun dir => do
      ArrayTests.check test
      let analysis ← ghdl dir #["-a", "--std=08", "fixture.vhdl"]
      if analysis.exitCode != 0 then
        let log := analysis.stdout ++ analysis.stderr
        unless test.label == "null-concatenation" && version.startsWith "GHDL 6.0.0 " &&
            analysis.exitCode == 1 && log.contains "GHDL Bug occurred" && log.contains "ghdl1-llvm" &&
            log.contains "raised ADA.ASSERTIONS.ASSERTION_ERROR : trans-chap7.adb:2060" do
          throw (IO.userError (describe analysis))
        discard <| checkedGhdl dir #["-s", "--std=08", "fixture.vhdl"]
        Results.record "Arrays" test.label "Completed" "Compiler crash"
        IO.println "Known difference in null-concatenation. GHDL fails translating two static null arrays."
        return
      let result ← ghdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
      let log := result.stdout ++ result.stderr
      if test.failure.isSome then
        let bounds := log.contains "bound check failure at fixture.vhdl:" ||
          (log.contains "out of bounds" && log.contains "at fixture.vhdl:")
        unless result.exitCode == 1 && bounds && !log.contains "GHDL Bug occurred" do
          throw (IO.userError (describe result))
        Results.matched "Arrays" test.label "Bounds error" (test.failure.getD "")
      else
        unless result.exitCode == 0 do throw (IO.userError (describe result))
        let lines := (result.stdout.splitOn "\n").filter (!·.isEmpty)
        let notes := lines.map fun line => (line.splitOn "(report note): ").getLast?
        if notes == [some "completed"] then Results.matched "Arrays" test.label "Completed"
        else if version.startsWith "GHDL 6.0.0 " && test.label == "nullMatrices" &&
            notes == [some "unequal null matrices", some "completed"] then
          Results.record "Arrays" test.label "Equal" "Unequal"
          IO.println "Known difference in nullMatrices. GHDL compares lengths before checking for null arrays."
        else throw (IO.userError (describe result))
  IO.println s!"Checked {ArrayTests.cases.length} local array simulations."

/-- Recognize the LLVM translation failures recorded in the ledger.
A successful compilation must still execute the entire bench. -/
private def targetFailure (version label : String) (analysis : IO.Process.Output) : Bool :=
  let log := analysis.stdout ++ analysis.stderr
  version.startsWith "GHDL 6.0.0 " && analysis.exitCode == 1 &&
    log.contains "GHDL Bug occurred" && log.contains "ghdl1-llvm" && match label with
    | "nested" => log.contains "CONSTRAINT_ERROR : trans-chap8.adb:3461 access check failed"
    | "component" | "binding" => log.contains "CONSTRAINT_ERROR : trans-chap9.adb:1273 access check failed"
    | "genericentity" | "seeded" => log.contains "CONSTRAINT_ERROR : trans-chap9.adb:2312 access check failed"
    | "named-target" => log.contains "translate_variable_array_aggr: cannot handle IIR_KIND_CHOICE_BY_EXPRESSION"
    | "slice-target" | "overlap" => log.contains "CONSTRAINT_ERROR : trans-chap3.adb:1191 access check failed"
    | _ => false

/-- Compare analysis rejections, runtime bounds errors and completion
reports separately. The composite fixtures use ordinary warning settings. -/
private def composites (version suite : String) (cases : List Composite.Case) : IO Unit := do
  for test in cases do
    withDesign test.label test.source fun dir => do
      Composite.check test
      let (status, note) := match test.expected with
        | .complete => ("Completed", "")
        | .reject reason => ("Rejected", reason)
        | .initialization reason => ("Initialization error", reason)
        | .bounds reason => ("Bounds error", reason)
        | .drivers reason _ => ("Driver conflict", reason)
      let record := fun result => Results.record suite test.label status result note
      let analysis ← analyze dir
      if version.startsWith "GHDL 6.0.0 " && analysis.exitCode == 1 then
        if test.label == "mappedfunc" && !analysis.stderr.contains "GHDL Bug occurred" &&
            analysis.stderr.contains "'return' expected" &&
            analysis.stderr.contains "';' is expected instead of 'generic'" then
          IO.println "GHDL skips the generic map in a function header."
          record "Rejected"
          return
        if ["mappedblock", "compmap"].contains test.label &&
            !analysis.stderr.contains "GHDL Bug occurred" &&
            analysis.stderr.contains "expression associated before its type" then
          IO.println s!"GHDL has no associated type for ports in {test.label}."
          record "Rejected"
          return
        if ["pick", "mark"].contains test.label && analysis.stderr.contains "GHDL Bug occurred" &&
            analysis.stderr.contains "TYPES.INTERNAL_ERROR : vhdl-sem.adb:2423" then
          let semantic ← ghdl dir #["-s", "--std=08", "fixture.vhdl"]
          unless semantic.exitCode == 2 && semantic.stderr.contains "GHDL Bug occurred" &&
              semantic.stderr.contains "TYPES.INTERNAL_ERROR : vhdl-sem.adb:2423" do
            throw (IO.userError (describe semantic))
          IO.println s!"GHDL fails in signature analysis for {test.label}. No simulation comparison."
          record "Compiler crash"
          return
        if ["constrained", "badmap", "funcmap", "wrongfuncmap"].contains test.label &&
            analysis.stderr.contains "GHDL Bug occurred" &&
            analysis.stderr.contains "TYPES.INTERNAL_ERROR : vhdl-sem_assocs.adb:1651" then
          IO.println s!"GHDL cannot check the explicit interface package map in {test.label}."
          record "Compiler crash"
          return
        if test.label == "defaultmap" && !analysis.stderr.contains "GHDL Bug occurred" &&
            analysis.stderr.contains "unexpected token 'default' in a primary" then
          IO.println "GHDL parses default as a primary in an interface package map."
          record "Rejected"
          return
      if test.label == "deferred" && version.startsWith "GHDL 6.0.0 " &&
          analysis.exitCode == 1 && !analysis.stderr.contains "GHDL Bug occurred" &&
          analysis.stderr.contains "full constant declaration must appear in package body" then
        IO.println "GHDL rejects the full declaration in a nested package body."
        record "Rejected"
        return
      if test.label == "parts-port" && version.startsWith "GHDL 6.0.0 " &&
          analysis.exitCode == 1 && analysis.stderr.contains "unexpected token 'inertial'" &&
          !analysis.stderr.contains "GHDL Bug occurred" then
        IO.println "GHDL rejects explicit inertial in parts-port. Comparing expr-port separately."
        record "Rejected"
        return
      if targetFailure version test.label analysis then
        discard <| checkedGhdl dir #["-s", "--std=08", "fixture.vhdl"]
        IO.println s!"Known GHDL analysis or translation failure in {test.label}. No simulation comparison."
        record "Compiler crash"
        return
      if let .reject _ := test.expected then
        if ← accepted analysis then
          unless version.startsWith "GHDL 6.0.0 " && test.label == "alias-overlap" do
            throw (IO.userError "GHDL accepted an invalid composite assignment")
          -- The two index labels denote the same variable through a reversed alias.
          let run ← checkedGhdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
          unless run.stdout.trimAscii.toString.endsWith "(report note): completed" do
            throw (IO.userError (describe run))
          IO.println "GHDL missed overlapping aggregate targets through an array alias."
          record "Accepted"
          return
        record status
        return
      unless analysis.exitCode == 0 do throw (IO.userError (describe analysis))
      let result ← ghdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
      -- §14.5.4 gives an unbound instance no effect. GHDL 6.0.0 initializes
      -- the caller's bit from the formal port even when no design is bound.
      if version.startsWith "GHDL 6.0.0 " && suite == "Subprograms" &&
          ["explicitOpen", "missingBinding"].contains test.label && result.exitCode == 1 &&
          result.stdout.contains "@1ns:(assertion failure): unbound output changed q to zero" &&
          !(result.stdout ++ result.stderr).contains "GHDL Bug occurred" then
        record "Signal changed to zero"
        return
      if let .drivers _ diagnostic := test.expected then
        let log := result.stdout ++ result.stderr
        unless result.exitCode == 1 && log.contains diagnostic && !log.contains "GHDL Bug occurred" do
          throw (IO.userError (describe result))
        record status
        return
      if test.expected matches .bounds _ | .initialization _ then
        let log := result.stdout ++ result.stderr
        let initialization := test.expected matches .initialization _
        unless log.contains "error during elaboration" == initialization do
          throw (IO.userError (describe result))
        let bounds := if test.label == "range" then "index (2) out of bounds (0 to 1) at fixture.vhdl:"
          else "bound check failure at fixture.vhdl:"
        unless result.exitCode == 1 && log.contains bounds &&
            !log.contains "GHDL Bug occurred" do
          throw (IO.userError (describe result))
      else
        let lines := (result.stdout.trimAscii.toString.splitOn "\n")
        unless result.exitCode == 0 && lines.length == 1 &&
            lines.all (·.endsWith "(report note): completed") do
          throw (IO.userError (describe result))
      record status
  IO.println s!"Checked {cases.length} composite and subprogram cases."

/-- Compare the small regressions, controls on both sides of expiry and the
full operand sweeps. The native expectations must hold before allowing an exception. -/
def run (version : String) : IO Unit := do
  Conformance.run
  arrays version
  composites version "Records" RecordTests.cases
  composites version "Aggregates" AggregateTests.cases
  composites version "Signals" SignalTests.cases
  composites version "Generics" GenericTests.cases
  composites version "Subprograms" SubprogramTests.cases
  booleanPrefix version
  Numeric.compareBench (suite := "Audit") version "conditions" LeanVHDLTest.Upstream.Semantics.conditions
    (rowCount := some 1)
  Numeric.compareBench (suite := "Audit") version "positional" LeanVHDLTest.Upstream.Semantics.positional (rowCount := some 1)
  Numeric.compareBench (suite := "Audit") version "mixedOperands" LeanVHDLTest.Upstream.Semantics.mixedOperands
    (rowCount := some 1)
  for test in ← cases do compareCase version test
  for time in [3, 5] do
    for repeated in [false, true] do
      Numeric.compareBench (suite := "Audit") version s!"expiry-{time}-{repeated}" (← expiry repeated time)
        (rowCount := some 7)
  for bit in [true, false] do
    for kind in ["signed", "unsigned"] do
      for (m, n) in [(2,5), (5,2), (3,4), (1,3), (4,1)] do mixedWidths version kind m n bit
      shifts version kind bit
      nullOperands version kind bit
      unless bit do levels version kind
      scalars version kind 1 15 bit
      scalars version kind 16 17 bit
    scalars version "signed" (-17) (-1) bit
  levels version "std_logic_vector"
  sweep version "resolution" 81
    "variable states : std_ulogic_vector(1 to 9) := \"UX01ZWLH-\";
    variable v : std_ulogic_vector(0 to 1);"
    "for i in 1 to 9 loop
      for j in 1 to 9 loop
        v(0) := states(i);
        v(1) := states(j);"
    ["v", "to_bitvector(v)", "to_bitvector(v, '1')", "to_01(v)", "to_x01(v)", "to_x01z(v)",
     "to_ux01(v)", "std_match(v(0),v(1))", "resolved(v)", "to_hstring(v)", "to_ostring(v)"]
  for (lo, hi) in [(-9, -1), (1, 9)] do
    sweep version s!"integers-{lo}-{hi}" (37 * 9) "variable x, y : integer;"
      s!"for i in -18 to 18 loop
      x := i;
      for j in {lo} to {hi} loop
        y := j;"
      ["x + y", "x - y", "x * y", "x / y", "x mod y", "x rem y", "abs x",
       "x > y", "x /= y", "x >= y", "x < y", "x <= y"]
  sweep version "physical-scaling" 55 "variable t : time;"
    "for i in -5 to 5 loop
      t := i * 1 fs;
      for j in 1 to 5 loop"
    ["t / j", "t / real(j)", "t * 0.5", "-t", "abs t", "t mod (j * 1 fs)", "t rem (j * 1 fs)",
     "t / 2 fs", "integer(real(i) * 0.5)", "integer(real(i) * 1.25)"]

end LeanVHDLTest.Differential.Audit
