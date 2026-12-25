/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Analyze
import LeanVHDL.ResolvedCore.Source

/-!
# Analysis regressions from the Billowitch test suite

These small designs isolate VHDL-2008 rules for declarations, signal
names, case alternatives and bounds. Each must parse first. The native
suite checks analysis without GHDL, and the optional comparison suite
passes the same sources to GHDL with runtime warnings promoted to errors.
-/

namespace LeanVHDLTest.Upstream.Analysis

open LeanVHDL.ResolvedCore

/-- An independent test of the analyzer's acceptance decision. -/
structure Case where
  /-- Language rule used to identify a failure. -/
  label : String
  /-- Source shared by the two compilers. -/
  source : String
  /-- True for the legal controls paired with the negative tests. -/
  valid : Bool := false

/-- Supply a complete context for a local declaration or process. -/
private def design (decls : String) (body : String := "") : String :=
  s!"entity bench is
end entity;

architecture sim of bench is
  {decls}
begin
  {body}
end architecture;"

/-- Use process-local variables for dynamic indices and array constraints. -/
private def sequential (decls body : String) (outer := "") : String :=
  design outer s!"process
    {decls}
  begin
    {body}
    wait;
  end process;"

/-- Exercise the rule that entity statements and procedures they invoke
must be passive. The signal is a formal to avoid external capture. -/
private def entityProcess (body : String) : String :=
  s!"entity bench is
  signal flag : bit;
  procedure drive(signal target : out bit) is
  begin
    target <= '1';
  end procedure;
begin
  process
  begin
    {body}
    wait;
  end process;
end entity;"

/-- A grouped set of positive and negative controls. -/
def cases : List Case := [
  ⟨"physical range requires bounds", design "type limits is range 0 to 99;
    type distance is range limits units mm; end units;", false⟩,
  ⟨"scalar range attribute", design "type limits is range 0 to 99;
    type distance is range limits'range units mm; end units;", false⟩,
  ⟨"array range attribute", design "type limits is array (0 to 99) of bit;
    type distance is range limits'range units mm; end units;", true⟩,
  ⟨"array indices require ranges", design "type table is array (5, 2) of integer;", false⟩,
  ⟨"library as subtype", sequential "variable x : work;" "null;", false⟩,
  ⟨"matrix slice", sequential "type matrix is array (1 to 5, 1 to 5) of bit;
    variable x : matrix;" "x(1 to 3, 1 to 3) := x(3 to 5, 3 to 5);", false⟩,
  ⟨"record choice expression", sequential "type pair is record a, b : integer; end record;
    variable x : pair;" "x := (1 + 1 => 20, b => 0);", false⟩,
  ⟨"missing type completion", design "type missing;", false⟩,
  ⟨"attribute class", design "signal q : bit; attribute n : integer;
    attribute n of q : constant is 1;", false⟩,
  ⟨"attribute forward reference", design "attribute n : integer;
    attribute n of q : signal is 1; signal q : bit;", false⟩,
  ⟨"attribute type", design "attribute n : integer; signal q : bit;
    attribute n of q : signal is 1.0;", false⟩,
  ⟨"attribute ordering", design "attribute n : integer; signal q : bit;
    attribute n of others : signal is 1; attribute n of q : signal is 2;", false⟩,
  ⟨"attribute coverage", design "attribute n : integer; signal a, b : bit;
    attribute n of a : signal is 1; attribute n of others : signal is 2;", true⟩,
  ⟨"attribute through alias", design "signal q : bit; alias b is q; attribute n : integer;
    attribute n of b : signal is 1;", true⟩,
  ⟨"duplicate through alias", design "signal q : bit; alias b is q; attribute n : integer;
    attribute n of b : signal is 1; attribute n of q : signal is 2;", false⟩,
  ⟨"attribute on label", design "attribute n : integer; attribute n of p : label is 1;"
    "p : process begin wait; end process;", true⟩,
  ⟨"attribute on unit", "entity bench is
  attribute n : integer;
  attribute n of bench : entity is 1;
end entity;", true⟩,
  ⟨"attribute outside unit", design "attribute n : integer;
    attribute n of bench : entity is 1;", false⟩,
  ⟨"attribute access type", design "type link is access bit; attribute n : link;", false⟩,
  ⟨"attribute access field", design "type link is access bit;
    type node is record child : link; end record;
    attribute n : node;", false⟩,
  ⟨"passive process", entityProcess "assert flag = '0';", true⟩,
  ⟨"active process", entityProcess "if false then flag <= '1'; end if;", false⟩,
  ⟨"active procedure", entityProcess "drive(flag);", false⟩,
  ⟨"dynamic sensitivity", sequential "variable k : integer := 0;" "wait on v(k);"
    "signal v : bit_vector(0 to 1);", false⟩,
  ⟨"static sensitivity", sequential "constant k : integer := 0;" "wait on v(k);"
    "signal v : bit_vector(0 to 1);", true⟩,
  ⟨"dynamic actual", sequential "variable k : integer := 0;" "observe(v(k));"
    "signal v : bit_vector(0 to 1);
    procedure observe(signal s : in bit) is begin null; end procedure;", false⟩,
  ⟨"invalid case range", sequential "variable n : natural;"
    "case n is when -1 to 5 => null; when others => null; end case;", false⟩,
  ⟨"case range", sequential "variable n : natural;"
    "case n is when 0 to 5 => null; when others => null; end case;", true⟩,
  ⟨"noncharacter case", sequential "variable x, y : boolean;"
    "case x & y is when others => null; end case;", false⟩,
  ⟨"record others", sequential "type pair is record a, b : bit; end record; variable p : pair;"
    "p := (others | a => '1');", false⟩,
  ⟨"null choice", sequential "variable v : bit_vector(1 to 1);"
    "v := (1 to 0 => '0', 1 => '1');", false⟩,
  ⟨"slice direction", sequential "variable v : bit_vector(1 to 4);"
    "v(1 to 2) := v(2 downto 1);", false⟩,
  ⟨"slice bounds", sequential "variable v : bit_vector(1 to 4);"
    "v(1 to 2) := v(4 to 5);", false⟩,
  ⟨"array lengths", sequential "variable v : bit_vector(1 to 4);"
    "v(1 to 2) := v;", false⟩,
  ⟨"valid slice", sequential "variable v : bit_vector(1 to 4);"
    "v(1 to 2) := v(3 to 4);", true⟩,
  ⟨"integer exponent", sequential "variable n : integer := 10 ** (-2);" "null;", false⟩,
  ⟨"universal limit", sequential "" "assert 2e26 = (2e13 * 1e13);", false⟩,
  ⟨"universal value", sequential "" "assert 2e16 = (2e8 * 1e8);", true⟩,
  ⟨"missing body", design "procedure p;", false⟩,
  ⟨"separate package", "package api is
  procedure p;
end package;", true⟩,
  ⟨"incomplete package body", "package api is
  procedure p;
end package;

package body api is
end package body;", false⟩,
  ⟨"later primary", "architecture sim of bench is
begin
end architecture;

entity bench is
end entity;", false⟩]

/-- Require both the expected outcome and a real source diagnostic.
Unsupported features and internal validator errors cannot pass as rejections. -/
def check (test : Case) : IO Unit := do
  let file ← IO.ofExcept (SourceFile.ofText "fixture.vhdl" test.source)
  match Semantic.Concurrent.analyzeFilesWithBounds [file] true with
  | .ok _ =>
    unless test.valid do throw (IO.userError s!"{test.label}: accepted invalid source")
  | .error errors =>
    if test.valid || !errors.any (fun e => e.origin.span.isSome &&
        e.code != .unsupported && e.code != .invalidCore) then
      throw (IO.userError s!"{test.label}: {repr errors}")

/-- Run every reduced design without downloading the upstream corpus. -/
def run : IO Unit := do
  cases.forM check
  IO.println s!"Passed {cases.length} upstream analysis regressions."

end LeanVHDLTest.Upstream.Analysis
