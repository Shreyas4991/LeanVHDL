/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Ghdl
import LeanVHDLTest.Standard.Fixed

/-!
# Comparing IEEE fixed-point arithmetic with GHDL

The optional runner compares the native fixtures and every nonzero
divisor for nine pairs of formats. Each report carries its input indices
and delimits every field, including the binary point. Warnings and error
reports have to agree in order, severity and text.
-/

namespace LeanVHDLTest.Differential.FixedPoint

open LeanVHDL LeanVHDL.ResolvedCore

/-- Run one unchanged VHDL source in each simulator. The LLVM linker can
write host diagnostics, so elaboration and simulation run separately. -/
private def check (version label source : String) (rows : Nat) : IO Unit :=
    withDesign label source fun dir => do
  let file ← IO.ofExcept (SourceFile.ofText "fixture.vhdl" source)
  let trace ← IO.ofExcept (LeanVHDL.trace file.tree (limits := {maxStatements := 5000000}))
  let notes := trace.messages.filter (·.severity == .note)
  unless notes.size == rows && notes.back?.any (·.text == "completed") &&
      trace.hasErrors == (["diagnostics", "logic levels"].contains label) do
    throw (IO.userError s!"{label} unexpected simulation result {notes.size} reports")
  let analysis ← analyze dir
  if analysis.exitCode != 0 then
    let log := analysis.stdout ++ analysis.stderr
    if label == "instances" && version.startsWith "GHDL 6.0.0 " && analysis.exitCode == 1 &&
        (log.splitOn "can't resolve overload").length == 5 &&
        (log.splitOn "function to_string [unresolved_sfixed return string]").length == 9 &&
        log.contains "fixed_generic_pkg.vhdl:68:8" && log.contains "fixed_generic_pkg.vhdl:1275:12" &&
        !log.contains "GHDL Bug occurred" then
      IO.println "Known difference in selected TO_STRING. GHDL retains the hidden implicit homograph."
      return
    throw (IO.userError (describe analysis))
  discard (checkedGhdl dir #["-e", "--std=08", "bench"])
  let result ← checkedGhdl dir #["-r", "--std=08", "bench", "--assert-level=failure"]
  let output := (result.stdout ++ result.stderr).replace "\r\n" "\n"
  let lines := (output.splitOn "\n").filter (!·.isEmpty)
  unless lines.length == trace.messages.size do
    throw (IO.userError s!"{label} produced {trace.messages.size} messages, GHDL produced {lines.length}")
  for m in trace.messages, line in lines do
    let ns := m.instant.timeFs / 1000000
    let instant := if ns == 0 then "0ms" else s!"{ns}ns"
    let suffix := s!":@{instant}:({m.kind} {m.severity}): {m.text}"
    unless ns * 1000000 == m.instant.timeFs && line.endsWith suffix do
      throw (IO.userError s!"{label} LeanVHDL {suffix}, GHDL {line}")
  IO.println s!"{label} matched {lines.length} fixed-point messages."

/-- Cross all encodings at a given pair of ranges. Each loop has a
physical time advance so a mismatch identifies the dividend. -/
private def sweep (version kind : String) (hi lo hi2 lo2 : Int) : IO Unit := do
  let l := (hi - lo + 1).toNat
  let r := (hi2 - lo2 + 1).toNat
  let left := 2 ^ l
  let right := 2 ^ r - 1
  let fields := ["a + b", "a - b", "a * b", "a / b", "a rem b", "a mod b",
    "minimum(a, b)", "maximum(a, b)", "divide(a, b, fixed_truncate, 0)",
    "divide(a, b, fixed_round, 1)", "reciprocal(b)", "resize(a, 0, -1)",
    "resize(a, 0, -1, fixed_wrap, fixed_round)", "resize(a, 0, -1, fixed_saturate, fixed_truncate)",
    "resize(a, 2, 1)", "resize(b, -1, -3)", "a sla -1", "a sra 1", "a srl 1"] ++
    (if kind == "sfixed" then ["-a", "abs a"] else [])
  let columns := fields.map (fun field => s!"to_string({field})") ++
    ["integer'image(to_integer(a))", "integer'image(to_integer(a, fixed_saturate, fixed_truncate))"]
  let row := String.intercalate " & \"|\" &\n          " columns
  let source := s!"library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
use ieee.fixed_float_types.all; use ieee.fixed_pkg.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable a : {kind}({hi} downto {lo});
    variable b : {kind}({hi2} downto {lo2});
  begin
    for i in 0 to {left - 1} loop
      a := to_{kind}(std_logic_vector(to_unsigned(i, {l})), a);
      for j in 1 to {right} loop
        b := to_{kind}(std_logic_vector(to_unsigned(j, {r})), b);
        report integer'image(i) & \",\" & integer'image(j) & \":\" &
          {row};
      end loop;
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"
  check version s!"{kind}({hi}:{lo}) by ({hi2}:{lo2})" source (left * right + 1)

/-- The selected overload controls the range used for the scalar.
Cross zero, both endpoints and the first out-of-range integers. -/
private def mixed (version kind : String) : IO Unit := do
  let start : Int := if kind == "sfixed" then -5 else 1
  let fields := ["a+i", "i-a", "a*i", "i*a", "i/a", "a/i", "a rem i", "a mod i",
    "i mod a", "i rem a", "minimum(i,a)", "maximum(a,i)", "a+r", "r-a", "a*r",
    "a/r", "r/a", "r mod a", "r rem a", "a mod r", "a rem r"]
  let reports := String.intercalate "\n        " (fields.map fun f => s!"report to_string({f});")
  let source := s!"library ieee; use ieee.std_logic_1164.all; use ieee.fixed_pkg.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable a : {kind}(1 downto -3) := \"10101\";
    variable r : real;
  begin
    for i in {start} to 5 loop
      r := real(i) / 4.0;
      if i /= 0 then
        {reports}
      end if;
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"
  let count := if start < 0 then 10 else 5
  check version (kind ++ " scalar operands") source (count * fields.length + 1)

/-- Compare REAL conversions at every eighth of a quantum across both
endpoints, with zero to three guard bits and both overflow policies. -/
private def conversion (version kind : String) : IO Unit := do
  let first : Int := if kind == "sfixed" then -144 else 0
  let source := s!"library ieee; use ieee.fixed_float_types.all; use ieee.fixed_pkg.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable r : real;
  begin
    for i in {first} to 144 loop
      r := real(i) / 32.0;
      report to_string(to_{kind}(r, 1, -2));
      report to_string(to_{kind}(r, 1, -2, fixed_wrap, fixed_truncate, 0));
      report to_string(to_{kind}(r, 1, -2, fixed_wrap, fixed_round, 1));
      report to_string(to_{kind}(r, 1, -2, fixed_wrap, fixed_round, 2));
      report to_string(to_{kind}(r, 1, -2, fixed_wrap, fixed_round, 3));
      report to_string(to_{kind}(r, 1, -2, fixed_saturate, fixed_truncate, 1));
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"
  check version (kind ++ " conversions") source ((145 - first).toNat * 6 + 1)

/-- Cross all nine states at different exponents. Ordered matching on a
don't-care must report the error and still reach the completion marker. -/
private def logicLevels (version : String) : IO Unit := do
  let source := "library ieee; use ieee.std_logic_1164.all; use ieee.fixed_pkg.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable states : std_ulogic_vector(0 to 8) := \"UX01ZWLH-\";
    variable a : sfixed(1 downto -2) := \"1101\";
    variable b : sfixed(1 downto -2) := \"1001\";
  begin
    for i in 0 to 8 loop
      a(0) := states(i);
      for j in 0 to 8 loop
        b(-1) := states(j);
        report to_string(a and b);
        report to_string(a xor b);
        report to_string(not a);
        report to_string(and a);
        report to_string(to_01(a,'-'));
        report to_string(to_x01(a));
        report to_string(to_x01z(a));
        report to_string(to_ux01(a));
        report to_string(a ?= b);
        report to_string(a ?< b);
        report boolean'image(a = b);
        report boolean'image(a /= b);
        report boolean'image(std_match(a,b));
        report to_string(maximum(a,b));
        report to_string(minimum(a,b));
        report to_string(resize(a,0,-1));
        report to_string(a + b);
        report to_string(a * b);
        report to_hstring(a);
        report to_ostring(b);
        report integer'image(find_leftmost(a, states(j)));
      end loop;
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"
  check version "logic levels" source (81 * 21 + 1)

/-- Keep a portable control for selected names. TO_SLV retains every
returned bit and avoids the two TO_STRING declarations in older GHDL. -/
def run (version : String) : IO Unit := do
  for (name, tree, expected) in FixedTests.cases do
    check version name tree.source (expected.length + 1)
    if name == "instances" then
      let mut control := tree.source
      for pkg in ["narrow", "wide"] do
        control := control.replace (pkg ++ ".to_string(") ("to_string(" ++ pkg ++ ".to_slv(")
      control := control.replace "));" ")));"
      check version "instance bits" control (expected.length + 1)
  logicLevels version
  for kind in ["ufixed", "sfixed"] do
    for (a,b,c,d) in [(1,-2,2,0), (2,-2,0,-3), (-1,-3,1,-1), (4,1,-1,-3),
        (0,0,0,0), (1,-1,0,0), (-2,-4,-1,-3), (2,0,2,0), (1,-1,2,-1)] do
      sweep version kind a b c d
    mixed version kind
    conversion version kind

end LeanVHDLTest.Differential.FixedPoint
