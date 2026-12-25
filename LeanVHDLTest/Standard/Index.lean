/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Semantic.Behavior.Analyze
import LeanVHDL.Standard.Sources

/-!
# Indexing the embedded VHDL-2008 libraries

The tests follow a BIT port from its declaration site to the type declared in
STD.STANDARD. They check implicit visibility, source locations and package identity
across all STD and IEEE units. A separate behavioral test uses the TEXTIO
interface to check overloaded calls against the built-in type environment.
-/

namespace LeanVHDLTest.StandardIndex

open LeanVHDL.ResolvedCore

/-- A design with no explicit library or use clauses. -/
vhdl consumer where
  entity sink is
    port (x : in BIT);
  end entity;
end vhdl

/-- Report index diagnostics without losing the source or error code. -/
private def must (result : Result α) : IO α :=
  IO.ofExcept (result.mapError reprStr)

/-- Fail the suite if an index invariant does not hold. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Fetch a quoted STD unit from the same catalog as the round-trip suite. -/
private def stdFile (name : String) : IO SourceFile := do
  let some file := Standard.sources.find? fun f =>
      f.library == "std" && f.name == s!"std/v08/{name}.vhdl"
    | throw (IO.userError s!"missing STD source '{name}' in the catalog")
  return file

/-- Require a specific diagnostic class so unrelated errors cannot satisfy a test. -/
private def rejects (code : ErrorCode) (result : Result α) : IO Unit := do
  match result with
  | .error errors =>
    ensure (errors.any (·.code == code)) s!"expected {repr code}, got {repr errors}"
  | .ok _ => throw (IO.userError s!"unexpected success, expected {repr code}")

/-- Build a basic VHDL designator for case-insensitive lookup. -/
private def ident (text : String) : Names.Designator :=
  .identifier (.basic text)

/-- Verify that STANDARD owns a real member scope and a single source declaration.
The package itself must have no implicit import or dependency on itself. -/
private def checkPackage (index : Units.Index) (source : Nat) : IO Units.IndexedUnit := do
  let some std := index.libraries.find? (·.name.key == "std")
    | throw (IO.userError "missing STD library")
  let [id] ← must (index.names.selectMember std.declaration (ident "STANDARD"))
    | throw (IO.userError "expected one STD.STANDARD declaration")
  let some pkg := index.units.find? (·.declaration == id)
    | throw (IO.userError "missing source unit for STD.STANDARD")
  let decl ← must (index.names.getDeclaration id)
  ensure (pkg.library == std.declaration && pkg.kind == .package_ &&
    decl.memberScope == some pkg.scope) "wrong owner or member scope for STD.STANDARD"
  ensure (index.externalPackages.isEmpty) "synthetic packages leaked into the source index"
  ensure (pkg.origin.source == source && pkg.origin == decl.origin &&
    pkg.origin.span.isSome && pkg.origin.span == pkg.tree.span?) "lost STANDARD source span"
  ensure (pkg.dependencies.isEmpty && index.names.scopes[pkg.contextScope.index]!.uses.isEmpty)
    "STANDARD imported itself"
  -- §13.2 excludes STANDARD from both implicit library names and the use clause.
  for name in ["std", "work"] do
    rejects .unresolvedName (index.names.lookupOne (index.names.point pkg.scope) (ident name))
  return pkg

/-- Look up BIT at the exact point where the consumer port is declared. Both
implicit and fully qualified lookup must find the type from the quoted package. -/
private def checkConsumer (files : List SourceFile) (standardPos : Nat) : IO Unit := do
  let index ← must (indexStandardFiles files)
  ensure (index.units.size == 2) "the consumer or package was dropped"
  let pkg ← checkPackage index standardPos
  let some sink := index.units.find? (·.kind == .entity)
    | throw (IO.userError "missing sink entity")
  ensure (sink.dependencies == [pkg.declaration]) "missing implicit STANDARD dependency"
  let env := index.names
  let port ← must (env.lookupOne (env.point sink.scope) (ident "x"))
  let some site := index.declarations.find? (·.declaration == port)
    | throw (IO.userError "missing port declaration site")
  let work ← must (env.lookupOne site.visibleAt (ident "work"))
  ensure (work == sink.library && work != pkg.library) "consumer inherited the wrong WORK"
  let bit ← must (env.lookupOne site.visibleAt (ident "BIT"))
  let path := [ident "std", ident "standard", ident "bit"]
  let selected ← must (env.resolveSelected site.visibleAt path)
  ensure (selected == [bit]) "implicit and selected BIT names have different identities"
  let decl ← must (env.getDeclaration bit)
  ensure (decl.kind == .type_ && decl.scope == pkg.scope && decl.origin.source == standardPos &&
    decl.origin.span.isSome) "BIT did not come from the quoted package"
  let library ← must (Semantic.analyzeIndex index)
  let some (.object input) := library.bindings[port.index]?.join
    | throw (IO.userError "consumer input has no object binding")
  let subtype := library.subtypes[input.subtype.index]!
  ensure (subtype.base == Semantic.Builtin.bit &&
    library.types[subtype.base.index]!.declaration == some bit)
    "the typed input lost the identity of the quoted BIT declaration"

/-- A package body supplied first must link to its real primary and retain
the implicit STANDARD dependency. -/
private def checkSecondary (standard : SourceFile) : IO Unit := do
  let files := [← stdFile "env-body", ← stdFile "env", standard]
  let index ← must (indexStandardFiles files)
  let pkg ← checkPackage index 2
  let some env := index.units.find? (·.origin.source == 1)
    | throw (IO.userError "missing ENV declaration")
  let some body := index.units.find? (·.origin.source == 0)
    | throw (IO.userError "missing ENV body")
  ensure (env.kind == .package_ && body.kind == .packageBody &&
    body.primary == some env.declaration) "ENV body linked to the wrong primary"
  ensure (env.dependencies.contains pkg.declaration &&
    body.dependencies.contains pkg.declaration && body.dependencies.contains env.declaration)
    "ENV lost a primary or implicit package dependency"

/-- Reanalysis keeps the last version of a primary. The normal index appends
the embedded package. In a supplied catalog, bootstrap must reject a replacement
that merely borrows the name STD.STANDARD. -/
private def checkReplacement (standard other : SourceFile) : IO Unit := do
  let builtin ← must (indexFiles [other])
  let (_, id) ← must builtin.standardDeclarations
  let declaration ← must (builtin.names.getDeclaration id)
  ensure (declaration.origin.source == 1) "the prelude did not supply STD.STANDARD"
  discard (must (Semantic.analyzeIndex builtin))
  for result in [indexStandardFiles [standard, standard], indexStandardFiles [other, standard]] do
    let index ← must result
    ensure (index.units.size == 1) "multiple active versions of STD.STANDARD"
    discard (checkPackage index 1)
    discard (must (Semantic.analyzeIndex index))
  let replaced ← must (indexStandardFiles [standard, other])
  let .error [diagnostic] := Semantic.analyzeIndex replaced
    | throw (IO.userError "expected rejection of a substituted STD.STANDARD")
  ensure (diagnostic.code == .invalidCore && diagnostic.origin.source == 1 &&
    diagnostic.message.contains "expected the embedded STD.STANDARD declaration")
    "bootstrap did not identify the substituted STD.STANDARD"

/-- Check package identity across logical libraries, missing primaries and cycles. -/
private def negativeCases (standard : SourceFile) : IO Unit := do
  let other := {standard with tree := [vhdl| package Standard is end; |]}
  rejects .unknownPackage (indexStandardFiles [other])
  rejects .unknownPackage (indexStandardFiles [{standard with library := "work"}])
  checkReplacement standard other
  let independent ← must (indexStandardFiles [standard, {other with library := "work"}])
  ensure (independent.units.size == 2) "same package name in a different library collided"
  let pkg ← checkPackage independent 0
  let some localPkg := independent.units.find? (·.library != pkg.library)
    | throw (IO.userError "missing local STANDARD package")
  ensure (localPkg.dependencies == [pkg.declaration])
    "WORK.STANDARD bypassed the implicit STD.STANDARD import"
  let orphan : SourceFile := {name := "body", tree := [vhdl| package body missing is end; |]}
  rejects .unresolvedName (indexStandardFiles [standard, orphan])
  let cycle : SourceFile := {name := "cycle", tree := [vhdl|
    use work.b.all; package a is end;
    use work.a.all; package b is end;
  |]}
  rejects .cyclicDependency (indexStandardFiles [standard, cycle])

/-- Find a primary by package or context name without assuming a catalog order. -/
private def primary (index : Units.Index) (name : String) : IO Units.IndexedUnit := do
  let some unit := index.units.find? fun unit =>
      !unit.kind.secondary && index.names.declarations[unit.declaration.index]!.name.key == (ident name).key
    | throw (IO.userError s!"missing primary {name}")
  return unit

/-- Check the complete, unmodified catalog in reverse source order. The index must
put dependencies first and preserve all declarations for later semantic analysis. -/
private def checkCatalog : IO Unit := do
  let index ← must (indexStandardFiles Standard.sources.reverse)
  ensure (index.units.size == 29 && index.externalPackages.isEmpty) "incomplete source catalog"
  for (kind, count) in [(Units.Kind.package_, 14), (.packageBody, 11),
      (.packageInstance, 2), (.context_, 2)] do
    ensure ((index.units.filter (·.kind == kind)).size == count) s!"wrong unit count for {repr kind}"
  for (name, prerequisites) in [
      ("fixed_pkg", ["fixed_generic_pkg", "fixed_float_types"]),
      ("float_generic_pkg", ["fixed_generic_pkg", "textio", "numeric_std"]),
      ("float_pkg", ["float_generic_pkg", "fixed_pkg", "fixed_float_types"]),
      ("ieee_std_context", ["std_logic_1164", "numeric_std"]),
      ("ieee_bit_context", ["numeric_bit"])] do
    let unit ← primary index name
    for prerequisite in prerequisites do
      let dependency ← primary index prerequisite
      ensure (unit.dependencies.contains dependency.declaration) s!"{name} lost {prerequisite}"
  ensure (index.packageLinks.size == 3) "missing generic interface or instance"
  for link in index.packageLinks do
    let formal := link.owner != link.declaration
    let target ← primary index (if link.owner == (← primary index "float_pkg").declaration then
      "float_generic_pkg" else "fixed_generic_pkg")
    ensure (link.template == target.declaration) "incorrect generic template"
    if formal then
      ensure (link.owner == (← primary index "float_generic_pkg").declaration)
        "formal package attached to the wrong unit"
    ensure (index.pending.contains (.specializePackage link)) "lost pending package map"
  let .error [diagnostic] := Semantic.analyzeIndex index
    | throw (IO.userError "expected a pending generic package specialization")
  let link ← must (index.names.getDeclaration index.packageLinks[0]!.declaration)
  ensure (diagnostic.code == .unsupported && diagnostic.origin == link.origin &&
    diagnostic.message.contains "generic package specialization")
    "the catalog failed before reaching its pending generic package"
  let pkg ← primary index "textio"
  let ids ← must (index.names.selectMember pkg.declaration (ident "BREAD"))
  ensure (ids.length == 2) "TEXTIO must export both BREAD overloads"
  for id in ids do
    let decl ← must (index.names.getDeclaration id)
    ensure (decl.kind == .overloadAlias && decl.signature == .pending &&
      decl.origin.source == pkg.origin.source) "BREAD is missing its source or pending signature"

/-- Exercise positional and named arguments, package selection and default arguments. -/
vhdl textConsumer where
  use std.textio.all;

  entity reader is
  end entity;

  architecture test of reader is
  begin
    process
      variable l : line;
      variable bits : bit_vector(7 downto 0);
      variable good : boolean;
    begin
      bread(l, bits);
      std.textio.bread(good => good, value => bits, l => l);
      bwrite(l, bits);
      wait;
    end process;
  end;
end vhdl

/-- Resolve TEXTIO aliases with the full package, including the two standard streams. -/
private def checkTextIO : IO Unit := do
  let checked ← must (Semantic.Behavior.analyzeFiles [{name := "reader", tree := textConsumer}])
  let library := checked.program.library
  let [body] := checked.program.bodies.toList | throw (IO.userError "expected one reader process")
  let [short, long, write, _] := body.statements | throw (IO.userError "reader calls missing")
  for (statement, name, arity) in [(short, "read", 2), (long, "read", 3), (write, "write", 4)] do
    let .call target args := statement.node | throw (IO.userError "expected a procedure call")
    let decl ← must (library.names.getDeclaration target)
    ensure (decl.kind == .procedure && decl.name.key == (ident name).key && args.length == arity)
      s!"wrong target or actuals for {name}"
    let .resolved profile := decl.signature | throw (IO.userError "target profile is pending")
    ensure (profile.parameters[1]? == some Semantic.Builtin.bitVector && profile.result.isNone)
      "TEXTIO alias selected the wrong overload"
    let aliasName := if name == "read" then "bread" else "bwrite"
    let aliases ← must (library.names.lookup (library.names.point body.scope) (ident aliasName))
    ensure (aliases.any fun id => library.bindings[id.index]! == some (.alias_ target))
      "body does not call the declaration selected by the alias"

/-- Validate diagnostics for missing templates, cycles and invalid specialization state. -/
private def checkGenericPackages : IO Unit := do
  let template : SourceFile := {name := "template", tree := [vhdl|
    package template is generic (n : integer); end;
  |]}
  let instanceFile : SourceFile := {name := "instance", tree := [vhdl|
    package actual is new work.template generic map (n => 3);
  |]}
  rejects .unresolvedName (indexFiles [instanceFile])
  let index ← must (indexFiles [instanceFile, template])
  discard (must (Semantic.analyzeIndex index))
  rejects .invalidCore ({index with packageLinks := #[]}.validate)
  rejects .invalidCore ({index with units := index.units.reverse}.validate)
  let ordinary := {template with tree := [vhdl| package template is end; |]}
  rejects .invalidBinding (indexFiles [instanceFile, ordinary])
  let cycle := {template with tree := [vhdl|
    package a is generic (package i is new work.b generic map (<>)); end;
    package b is generic (package i is new work.a generic map (<>)); end;
  |]}
  rejects .cyclicDependency (indexFiles [cycle])

/-- Check registration, order independence and the boundary with semantic analysis. -/
def run : IO Unit := do
  let standard ← stdFile "standard"
  let index ← must (indexStandardFiles [standard])
  ensure (index.units.size == 1) "expected one source package"
  discard (checkPackage index 0)
  ensure (index.pending.contains (.unitBody ⟨0⟩)) "STANDARD body work was silently discharged"
  ensure (index.pending.any fun task => match task with
    | .overloadProfile _ => true
    | _ => false) "missing pending overload profiles"
  let design : SourceFile := {name := "sink.vhd", tree := consumer}
  checkConsumer [standard, design] 0
  checkConsumer [design, {standard with library := "STD", name := "renamed.vhd"}] 1
  checkSecondary standard
  negativeCases standard
  discard (must (Semantic.analyzeFiles [design]))
  checkCatalog
  checkGenericPackages
  checkTextIO
  IO.println "Indexed all 29 STD and IEEE units and checked TEXTIO overload resolution."

end LeanVHDLTest.StandardIndex
