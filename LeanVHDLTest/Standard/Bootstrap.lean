/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Clock
import LeanVHDLTest.Standard.Extrema

/-!
# Semantic analysis of the embedded STANDARD package

These tests elaborate the clock example against the original STANDARD quotation.
They check the source of the predefined types, the numeric ranges and physical
units used by the evaluator, and the exact simulation times of both signals.
A separate package declares its own BIT to exercise nominal type identity.
-/

namespace LeanVHDLTest.StandardBootstrap

open LeanVHDL LeanVHDL.ResolvedCore

/-- Use a different filename so permission to define STANDARD cannot depend on it. -/
private def standard : SourceFile :=
  {name := "predefined", library := "std", tree := Standard.STD.standard}

/-- Preserve the diagnostic and source span on a failed analysis. -/
private def must (result : Result α) : IO α :=
  IO.ofExcept (result.mapError reprStr)

/-- Report the violated invariant in the native test log. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Find a subtype through the declaration exported by this package. -/
private def member (library : Semantic.Library) (pkg : DeclId) (name : String) :
    IO Semantic.Subtype := do
  let [id] ← must (library.names.selectMember pkg (.identifier (.basic name)))
    | throw (IO.userError s!"missing or ambiguous {name}")
  let some (.subtype sid) := library.bindings[id.index]?.join
    | throw (IO.userError s!"untyped {name}")
  let subtype := library.subtypes[sid.index]!
  ensure (subtype.declaration == some id) s!"lost source declaration for {name}"
  return subtype

/-- Compare the exact bounds of a scalar subtype with the embedded target profile. -/
private def bounds (library : Semantic.Library) (pkg : DeclId) (name : String)
    (left right : Rat) : IO Unit := do
  let .scalar range := (← member library pkg name).constraint
    | throw (IO.userError s!"missing {name} constraint")
  ensure (range.direction == .to &&
    Semantic.staticValue library range.left == some (.number left) &&
    Semantic.staticValue library range.right == some (.number right))
    s!"incorrect bounds for {name}"

open Semantic.Builtin in
/-- The generated REAL limits stand for the extrema of finite binary64. -/
private def profile (library : Semantic.Library) : IO Unit := do
  let (_, pkg) ← must library.index.standardDeclarations
  for (name, tid) in [("boolean", boolean), ("bit", bit), ("severity_level", severity),
      ("character", character), ("integer", integer), ("time", time), ("real", real),
      ("string", string), ("bit_vector", bitVector), ("universal_integer", universalInteger),
      ("universal_real", universalReal)] do
    let subtype ← member library pkg name
    ensure (subtype.base == tid && library.types[tid.index]!.declaration == subtype.declaration)
      s!"wrong nominal type for {name}"
  ensure (library.types[universalInteger.index]!.shape == .universalInteger &&
    library.types[universalReal.index]!.shape == .universalReal)
    "universal numeric types lost their literal categories"
  bounds library pkg "integer" (-2147483648) 2147483647
  bounds library pkg "natural" 0 2147483647
  bounds library pkg "positive" 1 2147483647
  bounds library pkg "time" (-9223372036854775808) 9223372036854775807
  bounds library pkg "delay_length" 0 9223372036854775807
  let maximum : Rat := (2 ^ 53 - 1) * 2 ^ 971
  bounds library pkg "real" (-maximum) maximum
  for (arrayType, indexName, elementType) in
      [(string, "positive", character), (bitVector, "natural", bit)] do
    let .array [indexId] elementId := library.types[arrayType.index]!.shape
      | throw (IO.userError "missing one-dimensional predefined array")
    let index ← member library pkg indexName
    ensure (library.subtypes[indexId.index]! == index &&
      library.subtypes[elementId.index]!.base == elementType)
      s!"incorrect index or element type for {library.types[arrayType.index]!.name}"
  let .physical units := library.types[time.index]!.shape
    | throw (IO.userError "TIME is not a physical type")
  ensure (units.length == TimeUnit.all.length) "missing TIME unit"
  for (unit, expected) in units.zip TimeUnit.all do
    let decl ← must (library.names.getDeclaration unit.declaration)
    ensure (decl.name.spelling == expected.symbol && unit.scale == expected.scaleFs &&
      decl.origin.span.isSome) s!"incorrect definition of {expected.symbol}"
  let .enumeration chars := library.types[character.index]!.shape
    | throw (IO.userError "CHARACTER is not an enumeration")
  ensure (chars.length == 256 && chars[0]?.any (·.key == "id:nul") &&
    chars[65]? == some (.characterLiteral 'A')) "CHARACTER literal positions changed"

/-- Run the published clock using only the supplied source declarations. -/
private def clock : IO Unit := do
  let bench : SourceFile := {name := "bench", tree := Examples.Clock.source}
  let index ← must (indexStandardFiles [bench, standard])
  let design ← must (Semantic.Concurrent.elaborateIndex index {entity := "bench"})
  let library := design.design.program.behavior.library
  ensure library.index.externalPackages.isEmpty "built-in package leaked into source analysis"
  profile library
  let trace ← must (Simulation.run design (.untilTime (.of 10 .ns)))
  let edges := [(Simulation.Instant.mk 0 0, Semantic.Value.enumeration 0),
    (⟨5000000, 0⟩, .enumeration 1), (⟨10000000, 0⟩, .enumeration 0)]
  ensure (trace.history "clk" == some edges) "quoted STANDARD changed the clock edges"
  let copy := edges.map fun (t, v) => ({t with delta := if t.timeFs == 0 then 0 else 1}, v)
  ensure (trace.history "mirror" == some copy) "quoted STANDARD changed delta propagation"

/-- An unrelated WORK.STANDARD package may reuse the names of predefined types. -/
private def shadowing : IO Unit := do
  let other : SourceFile := {name := "local", tree := [vhdl|
    package standard is
      type bit is (low, high);
      constant enabled : boolean := true and not false;
    end package;
  |]}
  let index ← must (indexStandardFiles [other, standard])
  let library ← must (Semantic.analyzeIndex index)
  let some pkg := index.units.find? (·.origin.source == 0)
    | throw (IO.userError "missing local STANDARD")
  let localBit ← member library pkg.declaration "bit"
  ensure (localBit.base != Semantic.Builtin.bit) "local BIT acquired the predefined type ID"
  let ops ← must (library.names.selectMember pkg.declaration (.operatorSymbol "not"))
  ensure ops.isEmpty "local BIT acquired a predefined logical operator"

/-- Reusing the name BIT cannot make an unrelated enumeration assignment compatible. -/
private def rejectMismatch : IO Unit := do
  let other : SourceFile := {name := "invalid", tree := [vhdl|
    package local_types is
      type bit is (low, high);
      constant wrong : std.standard.bit := high;
    end package;
  |]}
  let index ← must (indexStandardFiles [standard, other])
  let .error [diagnostic] := Semantic.analyzeIndex index
    | throw (IO.userError "expected one error for the unrelated enumeration")
  ensure (diagnostic.code == .typeMismatch && diagnostic.origin.source == 1 &&
    diagnostic.origin.span.isSome) s!"incorrect enumeration diagnostic: {repr diagnostic}"

/-- NOW reads physical time and ignores the current delta. A user function
with the same spelling must still call its own body. -/
vhdl timeBench where
  entity time_bench is
  end entity;

  architecture sim of time_bench is
    signal clk : bit := '0';
  begin
    process
    begin
      assert now = 0 ns;
      wait for 5 ns;
      clk <= not clk;
      assert now = 5 ns;
      wait for 0 ns;
      assert now = 5 ns and rising_edge(clk);
      wait;
    end process;
    process
      function now return time is
      begin
        return 17 ns;
      end function;
    begin
      wait for 2 ns;
      assert now = 17 ns and std.standard.now = 2 ns;
      wait;
    end process;
  end architecture;
end vhdl

/-- Exercise the ordinary quotation path, including the identity of the package. -/
private def services : IO Unit := do
  let files : List SourceFile := [{name := "time", tree := timeBench}]
  let index ← must (indexFiles files)
  let (_, pkg) ← must index.standardDeclarations
  let some unit := index.units.find? (·.declaration == pkg)
    | throw (IO.userError "default index lacks the STANDARD source")
  ensure (unit.origin.source == 1 && index.sources[0]!.tree == timeBench &&
    index.sources[1]!.tree == Standard.STD.standard) "source IDs shifted at bootstrap"
  let result ← IO.ofExcept (LeanVHDL.trace timeBench)
  ensure (!result.hasErrors && result.timeFs == 5000000 && result.lastDelta == 1)
    s!"unexpected NOW or edge result: {repr result.messages}"

/-- The base type TIME alone would allow negative results. Check the
identity of the subtype selected from the embedded STANDARD package. -/
private def resolutionProfile : IO Unit := do
  let library ← must (Semantic.analyzeFiles [])
  let (std, standard) ← must library.index.standardDeclarations
  let [env] ← must (library.names.selectMember std (.identifier (.basic "env")))
    | throw (IO.userError "missing STD.ENV")
  let [id] ← must (library.names.selectMember env (.identifier (.basic "resolution_limit")))
    | throw (IO.userError "missing STD.ENV.RESOLUTION_LIMIT")
  let some (.callable fn) := library.bindings[id.index]?.join
    | throw (IO.userError "unbound STD.ENV.RESOLUTION_LIMIT")
  let delay ← member library standard "delay_length"
  let result := fn.result.bind fun sid => library.subtypes[sid.index]?
  ensure (fn.pure_ && fn.parameters.isEmpty && result == some delay)
    "RESOLUTION_LIMIT must be a pure parameterless function returning DELAY_LENGTH"

/-- Check the quoted STANDARD profile, nominal typing and clock waveform. -/
def run : IO Unit := do
  ensure (numericRatio? "1E+3" == some (1000, 1) && numericRatio? "2#11#e+2" == some (12, 1) &&
    numericRatio? "1e-2" == some (1, 100) && (numericRatio? "1e+-2").isNone &&
    (numericRatio? "1e+").isNone) "invalid exponent sign handling"
  clock
  shadowing
  rejectMismatch
  services
  resolutionProfile
  for test in Extrema.cases do Composite.check test
  IO.println "Quoted STANDARD passed type, scope, physical unit and clock checks."

end LeanVHDLTest.StandardBootstrap
