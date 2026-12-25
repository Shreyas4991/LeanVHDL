/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.API
import LeanVHDL.ResolvedCore.Semantic.Analyze
import LeanVHDL.VHDLFrontEnd.Parser

/-!
# Name resolution and library tests

This suite checks which declarations are visible at different points in a VHDL design. It
exercises scope nesting, hiding, overloaded names, library imports and context references,
both in constructed environments and in parsed source files.
-/

namespace LeanVHDL.ResolvedCore.NamesTests
open Names VHDLFrontEnd

private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def must (result : Result α) : IO α :=
  match result with
  | .ok value => pure value
  | .error errors => throw (IO.userError (reprStr errors))

private def expectError (code : ErrorCode) (result : Result α) : IO Unit :=
  match result with
  | .error errors => ensure (errors.any (·.code == code)) s!"expected {repr code}, got {repr errors}"
  | .ok _ => throw (IO.userError s!"unexpected success; expected {repr code}")

private def ident (text : String) : Designator := .identifier (.basic text)

private def scopeTests : IO Unit := do
  let (outer, env) ← must (({} : Environment).openScope .entity ⟨0⟩)
  let (early, env) ← must (env.declare outer (ident "X") .constant)
  let pointBeforeInner := env.point outer
  let (inner, env) ← must (env.openScope .subprogram outer)
  let (late, env) ← must (env.declare outer (ident "later") .constant)
  ensure ((← must (env.lookupOne (env.point inner) (ident "x"))) == early) "basic identifiers lost case folding"
  ensure ((← must (env.lookup (env.point inner) (ident "later"))).isEmpty) "nested region sees a later enclosing declaration"
  ensure ((← must (env.lookup (pointBeforeInner) (ident "later"))).isEmpty) "historical lookup sees a future declaration"
  ensure ((← must (env.lookupOne (env.point outer) (ident "later"))) == late) "enclosing region lost its later declaration"
  let (shadow, env) ← must (env.declare inner (ident "x") .variable)
  ensure ((← must (env.lookupOne (env.point inner) (ident "X"))) == shadow) "local object failed to hide enclosing object"
  expectError .duplicate (env.declare inner (ident "X") .constant)
  let (capital, env) ← must (env.declare outer (.identifier (.extended "\\Case.With.Dot\\")) .constant)
  let (lower, env) ← must (env.declare outer (.identifier (.extended "\\case.with.dot\\")) .constant)
  ensure (capital != lower) "extended identifiers were folded"
  ensure ((← must (env.resolveSelected (env.point outer) [.identifier (.extended "\\Case.With.Dot\\")])) == [capital])
    "extended identifier was split at embedded dots"
  must env.validate
  expectError .invalidCore ({env with scopes := env.scopes.modify inner.index (fun s => {s with parent := some inner})}.validate)
  expectError .invalidCore ({env with declarations := env.declarations.modify early.index (fun d => {d with scope := ⟨9999⟩})}.validate)

private def importTests : IO Unit := do
  let (pa, env) ← must (({} : Environment).openScope .package_ ⟨0⟩)
  let (a, env) ← must (env.declare pa (ident "n") .constant)
  let (pb, env) ← must (env.openScope .package_ ⟨0⟩)
  let (b, env) ← must (env.declare pb (ident "n") .constant)
  let (consumer, env) ← must (env.openScope .entity ⟨0⟩)
  let before := env.point consumer
  let env ← must (env.use consumer (.all pa))
  ensure ((← must (env.lookup before (ident "n"))).isEmpty) "use clause appeared before its source position"
  let env ← must (env.use consumer (.all pb))
  expectError .ambiguous (env.lookupOne (env.point consumer) (ident "n"))
  let candidates ← must (env.lookup (env.point consumer) (ident "n"))
  ensure (candidates.contains a && candidates.contains b) "ambiguous use imports were silently chosen"
  let (localId, env) ← must (env.declare consumer (ident "n") .constant)
  ensure ((← must (env.lookupOne (env.point consumer) (ident "n"))) == localId) "direct declaration did not hide use-visible homographs"
  let (packageId, env) ← must (env.declare ⟨0⟩ (ident "p") .package_)
  let env ← must (env.setMemberScope packageId pb)
  let env ← must (env.use pb (.all pa))
  let (hidden, env) ← must (env.declare pa (ident "private_to_a") .constant)
  let _ := hidden
  ensure ((← must (env.selectMember packageId (ident "private_to_a"))).isEmpty) "package re-exported its use clauses"
  let env ← must (env.bindDirect consumer (ident "alias") packageId)
  ensure ((← must (env.resolveSelected (env.point consumer) [ident "alias", ident "n"])) == [b]) "selected member lookup escaped its package"
  must env.validate

private def overloadTests : IO Unit := do
  let (outer, env) ← must (({} : Environment).openScope .entity ⟨0⟩)
  let intProfile : Profile := {parameters := [Standard.integer], result := some Standard.integer}
  let bitProfile : Profile := {parameters := [Standard.bit], result := some Standard.bit}
  let (intFn, env) ← must (env.declare outer (ident "f") .function_ {} (.resolved intProfile))
  let (bitFn, env) ← must (env.declare outer (ident "f") .function_ {} (.resolved bitProfile))
  let (inner, env) ← must (env.openScope .subprogram outer)
  let (localFn, env) ← must (env.declare inner (ident "f") .function_ {} (.resolved intProfile))
  let candidates ← must (env.lookup (env.point inner) (ident "f"))
  ensure (candidates.contains localFn && candidates.contains bitFn && !candidates.contains intFn)
    "overload hiding discarded non-homographic enclosing overloads"
  ensure ((← must (env.selectOverload candidates [Standard.bit])) == bitFn) "nominal overload selection failed"
  expectError .duplicate (env.declare outer (ident "F") .function_ {} (.resolved intProfile))
  let (pending, env) ← must (env.declare outer (ident "g") .function_ {} .pending)
  expectError .unsupported (env.selectOverload [pending] [])
  let env ← must (env.bindProfile pending intProfile)
  ensure ((← must (env.selectOverload [pending] [Standard.integer])) == pending) "pending profile could not be resolved"
  let (duplicate, env) ← must (env.declare outer (ident "g") .function_ {} .pending)
  expectError .duplicate (env.bindProfile duplicate intProfile)
  let (_, env) ← must (env.declare outer (.characterLiteral 'A') .enumerationLiteral {} (.resolved {result := some Standard.bit}))
  let (_, env) ← must (env.declare outer (.characterLiteral 'a') .enumerationLiteral {} (.resolved {result := some Standard.bit}))
  must env.validate

private def sourceFile (name text : String) (library : String := "work") : IO SourceFile := do
  match parse .design text with
  | .ok tree => return {name, tree, library}
  | .error diagnostic => throw (IO.userError (diagnostic.format text))

private def lookup (index : Units.Index) (scope : ScopeId) (name : String) : IO DeclId :=
  must (index.names.lookupOne (index.names.point scope) (ident name))

private def unitTests : IO Unit := do
  let package ← sourceFile "defs.vhdl" "
    package defs is
      constant n : positive := 3;
      type state is (idle, busy);
      type packet is record value : integer; ready : boolean; end record;
      type link is access packet;
      type trace is file of character;
      type duration is range 0 to 1000 units tick; ns = 10 tick; end units duration;
      function f(x : integer) return integer;
      function f(x : bit) return bit;
    end package;
    package body defs is
      function f(x : integer) return integer is begin return x + 1; end function;
      function f(x : bit) return bit is begin return not x; end function;
    end package body;
    context imports is library devices; use devices.defs.all; end context;
    " "devices"
  let consumer ← sourceFile "main.vhdl" "
    library devices; context devices.imports;

    entity main is
      generic(n : positive := 2);
      port(a : in bit; q : out bit);
    end;

    architecture rtl of main is
      constant first, second : integer := n;
      component cell is generic(k : positive := n); port(d : in bit); end component;
    begin
      p: process(a)
        variable v : integer := n;
        file log : trace;
      begin
        for i in 1 to n loop q <= a; wait for 1 ns; end loop;
      end process;
      g: if n > 1 generate
        constant branch : integer := 1;
      begin q <= a;
      else generate
        constant branch : integer := 2;
      begin q <= a;
      end generate;
    end architecture;"
  let index ← must (indexFiles [consumer, package])
  ensure (index.units.size == 6) "lost primary or secondary design units"
  let some entity := index.units.find? (·.kind == .entity) | throw (IO.userError "missing entity")
  let some arch := index.units.find? (·.kind == .architecture) | throw (IO.userError "missing architecture")
  ensure (arch.primary == some entity.declaration) "architecture lost its entity reference"
  let n ← lookup index entity.scope "n"
  ensure ((index.names.declarations[n.index]!).kind == .generic_) "generic was instantiated or treated as an ordinary constant"
  let packet ← lookup index arch.scope "packet"
  let field ← must (index.names.selectMember packet (ident "value"))
  ensure (field.length == 1) "record fields lost their member region"
  let p ← lookup index arch.scope "p"
  let some process := index.names.declarations[p.index]!.memberScope | throw (IO.userError "missing process region")
  let v ← lookup index process "v"
  ensure (index.names.declarations[v.index]!.kind == .variable) "process local not indexed"
  let loopRegions := index.names.scopes.toList.filter (·.kind == .loop_)
  ensure (loopRegions.length == 1) "loop region was lost"
  ensure ((← must (index.names.lookup (index.names.point arch.scope) (ident "i"))).isEmpty) "loop parameter leaked"
  let first ← lookup index arch.scope "first"
  let second ← lookup index arch.scope "second"
  let some firstSite := index.declarations.find? (·.declaration == first) | throw (IO.userError "missing declaration site")
  let some secondSite := index.declarations.find? (·.declaration == second) | throw (IO.userError "missing declaration site")
  ensure (firstSite.visibleAt == secondSite.visibleAt) "grouped declaration initializers have different visibility points"
  ensure ((← must (index.names.lookup firstSite.visibleAt (ident "first"))).isEmpty) "initializer sees the object being declared"
  ensure (index.pending.length > index.units.size) "pending overload/type work was erased"
  must index.validate
  expectError .invalidCore ({index with units := index.units.modify 0 (fun unit => {unit with library := ⟨9999⟩})}.validate)
  expectError .invalidCore ({index with regions := #[]}.validate)
  expectError .invalidCore ({index with declarations := index.declarations.modify 0 (fun site =>
    {site with visibleAt := {scope := ⟨9999⟩, before := 0}})}.validate)
  let reversed ← must (indexFiles [package, consumer])
  ensure (reversed.units.size == index.units.size) "unit dependency indexing depends on file order"
  let sameName ← sourceFile "other.vhdl" "
    entity main is
    end;

    architecture rtl of main is begin end;" "another_library"
  let multi ← must (indexFiles [consumer, sameName, package])
  ensure ((multi.units.toList.filter (·.kind == .entity)).length == 2) "equal names in different libraries collided"
  let anotherEntity ← sourceFile "second.vhdl" "
    entity second_entity is
    end;

    architecture rtl of second_entity is begin end;"
  let multiple ← must (indexFiles [consumer, anotherEntity, package])
  ensure ((multiple.units.toList.filter (·.kind == .architecture)).length == 2) "architecture names were incorrectly global"
  let bad ← sourceFile "bad.vhdl" "
    entity x is
    end;

    architecture rtl of absent is begin end;"
  expectError .unresolvedName (indexFiles [bad])
  let first ← sourceFile "first.vhdl" "entity x is
    end;

    architecture rtl of x is begin end;"
  let latest ← sourceFile "latest.vhdl" "entity X is
    end;"
  let revised ← must (indexFiles [first, latest])
  let some rtl := revised.units.find? (·.kind == .architecture)
    | throw (IO.userError "dependent architecture lost during replacement")
  let some entity := revised.units.find? (·.kind == .entity)
    | throw (IO.userError "missing replacement entity")
  ensure (entity.origin.source == 1 && rtl.dependencies.contains entity.declaration)
    "dependent architecture used a stale primary"
  let duplicate ← sourceFile "dup.vhdl" "
    entity x is
    end;

    package X is end;"
  expectError .duplicate (indexFiles [duplicate])
  let cycle ← sourceFile "cycle.vhdl" "
    use work.b.all; package a is end;
    use work.a.all; package b is end;"
  expectError .cyclicDependency (indexFiles [cycle])
  let contextCycle ← sourceFile "contexts.vhdl" "
    context a is library contexts; context contexts.b; end;
    context b is library contexts; context contexts.a; end;" "contexts"
  expectError .cyclicDependency (indexFiles [contextCycle])
  let missingImport ← sourceFile "missing.vhdl" "
    use devices.defs.all;

    entity x is
    end;"
  expectError .unresolvedName (indexFiles [missingImport, package])
  let clauseIsolation ← sourceFile "isolation.vhdl" "
    library ieee; use ieee.std_logic_1164.all;

    entity one is
      end;  entity two is
    end;"
  let isolated ← must (indexFiles [clauseIsolation])
  let some two := isolated.units.find? (fun unit => isolated.names.declarations[unit.declaration.index]!.name.key == (ident "two").key)
    | throw (IO.userError "missing second entity")
  ensure ((← must (isolated.names.lookup (isolated.names.point two.scope) (ident "std_logic"))).isEmpty)
    "context clause leaked into the next primary unit"
  let operators ← sourceFile "operators.vhdl" "
    library ieee; use ieee.std_logic_1164.all;

    entity ops is
    end;"
  let ops ← must (indexFiles [operators])
  let some unit := ops.units.find? (·.kind == .entity)
    | throw (IO.userError "missing entity in standard environment")
  let scope := unit.scope
  let typed ← must (Semantic.analyzeIndex ops)
  let functions ← must (typed.names.lookup (typed.names.point scope) (.operatorSymbol "and"))
  ensure (functions.length == 11) "missing scalar, vector, mixed or reduction AND overloads"
  let bitAnd ← must (typed.names.selectOverload functions [Semantic.Builtin.bitVector]
    (some Semantic.Builtin.bit))
  ensure (typed.names.declarations[bitAnd.index]!.predefined) "BIT_VECTOR reduction must be predefined"
  let logicAnd ← must (typed.names.selectOverload functions [Standard.logic, Standard.logic] (some Standard.logic))
  ensure ((ops.names.declarations[logicAnd.index]!).kind == .function_) "logic overload has wrong declaration category"
  let _ ← lookup ops scope "true"
  let _ ← lookup ops scope "ns"
  let literals ← must (ops.names.lookup (ops.names.point scope) (.characterLiteral '1'))
  ensure (literals.length == 3) "character, bit, and IEEE logic enumeration overloads were conflated"
  let badMember ← sourceFile "bad_member.vhdl" "
    use std.standard.no_such_member;

    entity x is
    end;"
  expectError .unresolvedName (indexFiles [badMember])

private def scalarIntegration : IO Unit := do
  let file ← sourceFile "simple.vhdl" "
    entity t is
      port (a : in bit; q : out bit);
    end;

    architecture rtl of t is begin q <= a; end;"
  let analysis ← must (analyze [file])
  ensure (analysis.unitIndex.units.size == 3) "scalar analysis bypasses general declaration indexing"
  let first ← must (elaborateAnalyzed analysis {entity := "t"})
  let second ← must (elaborateAnalyzed analysis {entity := "t", architecture := some "rtl"})
  ensure (first.design.drivers.size == 1 && second.design.drivers.size == 1) "reusable analysis failed elaboration"

def run : IO Unit := do
  scopeTests
  importTests
  overloadTests
  unitTests
  scalarIntegration
  IO.println "General declaration tests passed: lexical points, overloads, imports, libraries, packages, contexts, nested regions, and separate elaboration."

end LeanVHDL.ResolvedCore.NamesTests
