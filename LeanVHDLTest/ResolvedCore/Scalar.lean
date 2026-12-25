/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.API
import LeanVHDLTest.ResolvedCore.Names
import LeanVHDLTest.ResolvedCore.Fixtures

/-!
# Scalar elaboration and validation tests

These tests exercise name lookup, scalar logic and hierarchy construction through the public
elaboration API. They also modify valid designs and check that the independent validator
detects the resulting inconsistencies.

`lake exe resolved_core_tests` runs this suite together with the declaration and visibility
tests.
-/

namespace LeanVHDL.ResolvedCore.Tests
open VHDLFrontEnd

/-- Report the failed invariant as a test failure. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Parse VHDL before checking scalar elaboration diagnostics. -/
private def parsed (source : String) : IO SourceFile := do
  match parse .design source with
  | .ok tree => return { name := "fixture.vhdl", tree }
  | .error error => throw (IO.userError (error.format source))

/-- Require a checked scalar hierarchy for the selected top. -/
private def accept (source : String) (top : TopLevel := {entity := "t"}) : IO Design := do
  let file ← parsed source
  match elaborateFiles [file] top with
  | .ok checked => return checked.design
  | .error errors => throw (IO.userError (String.intercalate "\n" (errors.map (·.format #[file]))))

/-- Require the expected diagnostic for this parsed design. -/
private def reject (source : String) (code : ErrorCode) (top : TopLevel := {entity := "t"}) : IO Unit := do
  let file ← parsed source
  match elaborateFiles [file] top with
  | .error errors => ensure (errors.any (·.code == code)) s!"expected {repr code}, got {repr errors}"
  | .ok _ => throw (IO.userError s!"unexpectedly accepted fixture expecting {repr code}:\n{source}")

/-- Construct a small entity with configurable declarations, statements and ports. -/
private def unit (declarations body : String) (ports : String := "a : in bit; q : out bit") : String :=
  s!"library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

entity t is
  port ({ports});
end entity t;

architecture rtl of t is
{declarations}
begin
{body}
end architecture rtl;"

/-- Reusable leaf entity for hierarchy and association tests. -/
private def cell :=
  "entity cell is
  port(a : in bit := '1'; q : out bit);
end;

architecture rtl of cell is begin q <= a; end;\n\n"

/-- Instantiate the leaf with the supplied association list. -/
private def hierarchical (mapping : String) : String :=
  cell ++ unit "" s!"u : entity work.cell(rtl) port map ({mapping});"

/-- Collect driver transactions from the branches of a bounded statement traversal. -/
private def schedules : Nat → Stmt → List (DriverId × List WaveformElement)
  | 0, _ => []
  | n+1, .branch _ yes no => (yes ++ no).flatMap (schedules n)
  | _, .schedule driver waveform _ => [(driver, waveform)]
  | _, _ => []

/-- Inspect elaborated structures for supported source designs. -/
private def positiveFixtures : IO Unit := do
  discard (accept (unit "" "q <= a after 0.1 fs;"))
  let simple ← accept (unit "" "Q <= not A after 2#1.1# ns;")
  let [(_, [wave])] := simple.processes.toList.flatMap (fun p => p.body.flatMap (schedules 8))
    | throw (IO.userError "missing simple waveform")
  ensure (staticValue? simple wave.after == some (.time 1500000)) "based physical literal lost exactness"
  discard (accept (unit "" "q <= transport a after 0.5 ps, not a after 1 ps;"))
  discard (accept (unit "" "q <= reject 5 ps inertial a after 20 ps;"))
  discard (accept (unit "" "q <= a when a = '1' else not a;"))
  discard (accept (unit "" "p: process(all) begin if a = '1' then q <= a; else q <= '0'; end if; end process p;"))
  let locals ← accept (unit "constant seed : integer := 3;"
    "p: process(a)
       constant start : integer := seed;
       variable seed : integer := start + 1;
     begin
       seed := seed + 1;
       q <= a;
     end process p;")
  ensure (locals.objects.toList.any (fun o => o.kind == .variable && o.initial == some (.integer 4)))
    "an earlier declaration lost the outer seed before the local declaration"
  discard (accept (unit "signal \\Case\\, \\case\\ : bit;" "\\Case\\ <= a; \\case\\ <= a; q <= \\Case\\;"))
  discard (accept (unit "" "q <= a; q <= not a;" "a : in std_logic; q : out std_logic"))
  discard (accept (hierarchical "a, q"))
  discard (accept (hierarchical "q => q, a => a"))
  discard (accept (hierarchical "a => open, q => q"))
  discard (accept (hierarchical "q => open"))
  let multiple := unit "" "q <= a;" ++ "\n\narchitecture alternative of t is begin q <= not a; end;"
  discard (accept multiple {entity := "t", architecture := some "alternative"})
  discard (accept (unit "" "q <= ieee.std_logic_1164.\"not\"(a);" "a : in std_logic; q : out std_logic"))

/-- Verify distinct diagnostic categories for invalid scalar designs. -/
private def negativeFixtures : IO Unit := do
  reject (unit "constant seed : integer := 3;"
    "process(a) variable seed : integer := SEED + 1; begin q <= a; end process;") .unresolvedName
  reject (unit "" "q <= missing;") .unresolvedName
  reject (unit "signal X, x : bit;" "q <= a;") .duplicate
  reject (unit "" "q <= a;" "a : in bit; A : out bit") .duplicate
  reject ((unit "" "q <= a;").replace "end entity t;" "end entity wrong;") .invalidBinding
  reject ((unit "" "q <= a;" "a : in std_logic; q : out std_logic").replace "use ieee.std_logic_1164.all;" "") .unresolvedName
  reject ((unit "" "q <= a;").replace "library ieee;" "library nonexistent;") .unknownLibrary
  reject ((unit "" "q <= a;").replace "use ieee.numeric_std.all;" "use ieee.no_such_package.all;") .unknownPackage
  reject (unit "" "q <= true;") .typeMismatch
  reject (unit "" "q <= a and true;") .typeMismatch
  reject (unit "" "a <= q;") .typeMismatch
  reject (unit "" "q <= a; q <= not a;") .invalidDriver
  reject (unit "" "p: process(a) begin if rising_edge('1') then q <= a; end if; end process;") .typeMismatch
  reject (unit "" "p: process(a) begin wait for 1 ns; end process;") .unsupported
  reject (unit "" "postponed process(a) begin q <= a; end postponed process;") .unsupported
  reject (unit "" "p: postponed process(a) begin q <= a; end postponed process p;") .unsupported
  reject (unit "" "p: process(a) begin q <= a; end process wrong;") .invalidBinding
  reject (unit "" "g: for i in 0 to 2 generate q <= a; end generate;") .unsupported
  reject (unit "signal v : bit_vector(1 downto 0);" "q <= a;") .unsupported
  reject (unit "signal r : real;" "q <= a;") .unresolvedName
  reject (unit "constant n : integer := 2.0;" "q <= a;") .unsupported
  reject (unit "constant n : integer := 10e-1;" "q <= a;") .invalidLiteral
  reject (unit "" "q <= a after -1 ps;") .invalidLiteral
  reject (unit "" "q <= a after 2 ps, a after 1 ps;") .invalidLiteral
  reject (unit "" "q <= reject 21 ps inertial a after 20 ps;") .invalidLiteral
  reject (unit "" "u: absent port map(a, q);") .unresolvedName
  reject (hierarchical "a => a, a => a, q => q") .invalidPortMap
  reject (hierarchical "absent => a, q => q") .invalidPortMap
  reject (hierarchical "a => a, q") .invalidPortMap
  reject (hierarchical "a => a, q => '1'") .invalidPortMap
  reject (hierarchical "a => a, q => a") .invalidPortMap
  reject ((hierarchical "q => q").replace "a : in bit := '1'" "a : in bit") .invalidPortMap
  reject ((hierarchical "a, q").replace "a : in bit := '1'" "a : in boolean") .typeMismatch
  reject (cell ++ unit "component cell is port(a : in boolean; q : out bit); end component;"
    "u: cell port map(a, q);") .invalidBinding
  reject (unit "" "u: entity work.t port map(a, q);") .recursiveHierarchy
  reject (unit "" "q <= a;" ++ "\n\narchitecture alternative of t is begin q <= not a; end;") .ambiguous
  reject ((unit "" "q <= a;").replace "  port (" "  generic(n : integer := 1);\n  port (")
    .unsupported

/-- Verify that structural validation detects corrupted designs. -/
private def mutationTests (d : Design) : IO Unit := do
  let expectInvalid (d : Design) : IO Unit :=
    ensure (match validate d with | .error _ => true | .ok _ => false) "validator accepted a corrupted core"
  expectInvalid {d with root := ⟨9999⟩}
  expectInvalid {d with subprograms := #[]}
  expectInvalid {d with objects := d.objects.modify 0 (fun o => {o with subtype := ⟨9999⟩})}
  expectInvalid {d with drivers := d.drivers.modify 0 (fun driver => {driver with owner := ⟨9999⟩})}
  expectInvalid {d with instances := d.instances.modify 1 (fun inst => {inst with parent := some ⟨1⟩})}
  expectInvalid {d with objects := d.objects.modify 0 (fun o => {o with aliasOf := some ⟨0⟩})}
  expectInvalid {d with processes := d.processes.modify 0 (fun p => {p with body := [.branch
    {type := Standard.bit, term := .literal (.bit true)} [] []]})}
  expectInvalid {d with processes := d.processes.modify 0 (fun p => {p with sensitivity := [⟨9999⟩]})}
  expectInvalid {d with instances := d.instances.modify 1 (fun inst => {inst with bindings := []})}

/-- Check resolution, edge detection and truth-table invariants for scalar logic. -/
private def logicTests : IO Unit := do
  ensure (Logic.resolve [.dc] == .dc && Logic.resolve [] == .z) "resolution singleton/empty rule is wrong"
  ensure (Logic.resolve [.one, .zero] == .x && Logic.resolve [.high, .low] == .w) "resolution strengths are wrong"
  ensure (Logic.risingEdge true .low .high && !Logic.risingEdge false .zero .one &&
    !Logic.risingEdge true .x .one && Logic.fallingEdge true .high .low) "edge rules are wrong"
  for a in Logic.all do
    ensure (Logic.ofChar? a.toChar == some a) "logic character roundtrip failed"
    for b in Logic.all do
      ensure (a.and b == b.and a && a.or b == b.or a && a.xor b == b.xor a &&
        Logic.resolvePair a b == Logic.resolvePair b a) "scalar truth tables lost symmetry"
  ensure (Logic.and .zero .u == .zero && Logic.or .one .u == .one && Logic.xor .u .z == .u)
    "unknown propagation rules are wrong"

/-- Check declaration indexing, scalar elaboration and independent validation. -/
def run : IO Unit := do
  NamesTests.run
  match indexFiles Fixtures.scopes with
  | .ok index =>
    ensure (index.units.size == 5 && !index.pending.isEmpty) "general source example lost units or pending work"
  | .error errors => throw (IO.userError (reprStr errors))
  logicTests
  let d ← accept (hierarchical "a, q")
  positiveFixtures
  negativeFixtures
  mutationTests d
  IO.println "Resolved-core tests passed: generic hierarchy, scalar semantics, binding diagnostics, and validator corruption checks."

end LeanVHDL.ResolvedCore.Tests
