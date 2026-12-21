/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Model

/-!
# Initial semantic environment

`bootstrapStandard` builds the analyzer's initial typed library from the declaration index.
It assigns the predefined types their shapes and bounds, connects logic subtypes to their
resolver, and installs bindings for built-in declarations.

For a source index, the package scope determines which declarations receive the
predefined identities. The ordinary declaration analyzer then fills in their
literals, ranges, physical units and array bounds from the quotation.
-/

namespace LeanVHDL.ResolvedCore.Semantic

/-- A locally static numeric literal with its original source location. -/
def numberExpr (type : TypeId) (number : Rat) (origin : Origin := {}) : Expr :=
  {type, term := .literal (.number number), staticness := .local, origin}

/-- The analyzer and evaluator share these nominal IDs. Other types in the
quotation get ordinary fresh IDs when the analyzer reserves source declarations. -/
private def standardTypes : List (String × TypeId) := [
  ("boolean", Builtin.boolean), ("bit", Builtin.bit), ("character", Builtin.character),
  ("severity_level", Builtin.severity), ("universal_integer", Builtin.universalInteger),
  ("universal_real", Builtin.universalReal), ("integer", Builtin.integer),
  ("real", Builtin.real), ("time", Builtin.time), ("string", Builtin.string),
  ("bit_vector", Builtin.bitVector)]

/-- Only the original type declarations can occupy the reserved slots. -/
private def reserveTypes (library : Library) (pkgId : DeclId)
    (types : List (String × TypeId)) : Result Library := do
  let pkg ← library.names.getDeclaration pkgId
  let mut result := library
  for (name, tid) in types do
    let [id] ← library.names.selectMember pkgId (.identifier (.basic name))
      | errorAt pkg.origin .invalidCore s!"expected one {pkg.name.spelling}.{name} declaration"
    let decl ← library.names.getDeclaration id
    unless decl.kind == .type_ && decl.origin.source == pkg.origin.source do
      errorAt decl.origin .invalidCore s!"expected a type declaration for {pkg.name.spelling}.{name}"
    let nominal := library.types[tid.index]!
    let sid := nominal.firstSubtype
    result := {result with
      bindings := result.bindings.set! id.index (some (.subtype sid))
      subtypes := result.subtypes.modify sid.index fun sub => {sub with declaration := some id}
      types := result.types.modify tid.index fun ty =>
        {ty with name := decl.name.spelling, declaration := some id}}
  return result

/-- Reserve the embedded package types and supply profiles for the remaining
native declarations. Source subtype analysis supplies both IEEE resolvers. -/
def bootstrapStandard (index : Units.Index) : Result Library := do
  let (_, standard) ← index.standardDeclarations
  let names := index.names
  -- Reserve the fixed slots in Builtin. Source declarations supply the
  -- incomplete shapes. Only IEEE logic and universal literals need initial shapes.
  let shapes : Array TypeShape := #[
    .incomplete, .incomplete, .enumeration (Logic.all.map (fun l => .characterLiteral l.toChar)),
    .incomplete, .incomplete, .array [⟨3⟩] ⟨2⟩, .incomplete, .incomplete,
    .incomplete, .incomplete, .incomplete, .universalInteger, .universalReal,
    .array [⟨3⟩] ⟨2⟩, .array [⟨3⟩] ⟨2⟩,
    .array [⟨3⟩] ⟨1⟩, .array [⟨3⟩] ⟨1⟩]
  let mut library : Library := {
    index, names, types := shapes.mapIdx (fun index shape => {shape, firstSubtype := ⟨index⟩, baseSubtype := ⟨index⟩}),
    subtypes := (List.range shapes.size).toArray.map (fun index => {base := ⟨index⟩}),
    bindings := Array.replicate names.declarations.size none,
    pendingBodies := (List.range index.units.size).map (fun n => ⟨n⟩) }
  let pkg ← names.getDeclaration standard
  let some source := index.sources[pkg.origin.source]?
    | errorAt pkg.origin .invalidCore "missing source for STD.STANDARD"
  unless source.library.toLower == "std" && source.tree == Standard.STD.standard do
    errorAt pkg.origin .invalidCore "expected the embedded STD.STANDARD declaration"
  library := ← reserveTypes library standard standardTypes
  if let some logic := index.logicPackage? then
    if let some body := index.units.findIdx? (fun unit => unit.kind == .packageBody &&
        index.isLogicBody unit.origin.source unit.primary) then
      library := {library with
        logicScope := (← names.getDeclaration logic).memberScope
        pendingBodies := library.pendingBodies.filter (·.index != body)}
    library := ← reserveTypes library logic
      [("std_ulogic", Builtin.logic), ("std_ulogic_vector", Builtin.logicVector)]
  if let some numeric := index.numericPackage? then
    if let some body := index.units.findIdx? (fun unit => unit.kind == .packageBody &&
        index.isNumericBody unit.origin.source unit.primary) then
      library := {library with
        numericScope := (← names.getDeclaration numeric).memberScope
        pendingBodies := library.pendingBodies.filter (·.index != body)}
    library := ← reserveTypes library numeric
      [("unresolved_unsigned", Builtin.unsigned), ("unresolved_signed", Builtin.signed)]
  if let some numeric := index.numericBitPackage? then
    if let some body := index.units.findIdx? (fun unit => unit.kind == .packageBody &&
        index.isNumericBitBody unit.origin.source unit.primary) then
      library := {library with
        numericBitScope := (← names.getDeclaration numeric).memberScope
        pendingBodies := library.pendingBodies.filter (·.index != body)}
    library := ← reserveTypes library numeric
      [("unsigned", Builtin.bitUnsigned), ("signed", Builtin.bitSigned)]
  if let some math := index.mathRealPackage? then
    if index.units.any (fun unit => unit.kind == .packageBody &&
        index.isMathRealBody unit.origin.source unit.primary) then
      library := {library with mathRealScope := (← names.getDeclaration math).memberScope}
  if let some template := index.fixedTemplate? then
    if let some body := index.units.findIdx? (fun unit => unit.kind == .packageBody &&
        index.isFixedBody unit.origin.source unit.primary) then
      let instances := index.packageLinks.toList.filterMap fun link =>
        if link.template == template && link.specialized then some link.declaration else none
      library := {library with
        fixedScopes := (template :: instances).filterMap fun id =>
          names.declarations[id.index]?.bind (·.memberScope)
        pendingBodies := library.pendingBodies.filter (·.index != body)}
  if let some template := index.floatTemplate? then
    if let some body := index.units.findIdx? (fun unit => unit.kind == .packageBody &&
        index.isFloatBody unit.origin.source unit.primary) then
      let instances := index.packageLinks.toList.filterMap fun link =>
        if link.template == template && link.specialized then some link.declaration else none
      library := {library with
        floatScopes := (template :: instances).filterMap fun id =>
          names.declarations[id.index]?.bind (·.memberScope)
        pendingBodies := library.pendingBodies.filter (·.index != body)}
  for (d, position) in names.declarations.toList.zipIdx do
    let id : DeclId := ⟨position⟩
    if index.declarations.any (·.declaration == id) || index.implicitOperators.any (·.declaration == id) then continue
    if d.kind == .function_ || d.kind == .procedure then
      let .resolved profile := d.signature | errorAt d.origin .invalidCore "unresolved bootstrap signature"
      let parameters := profile.parameters.zipIdx.map fun (type, p) => {
        subtype := library.types[type.index]!.firstSubtype,
        class_ := if ["id:rising_edge", "id:falling_edge"].contains d.name.key then .signal else .constant,
        name := some (.identifier (.basic (if d.kind == .procedure then "status" else if p == 0 then "l" else "r"))) : Formal}
      let operator := match d.name with | .operatorSymbol op => op | .identifier i => i.key | _ => ""
      library := {library with bindings := library.bindings.set! position (some (.callable {
        parameters, result := profile.result.map (fun t => library.types[t.index]!.firstSubtype), pure_ := d.kind != .procedure, primitive := some operator}))}
  return library

end LeanVHDL.ResolvedCore.Semantic
