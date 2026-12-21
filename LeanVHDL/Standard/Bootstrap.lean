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

/-- Reserve the predefined type slots for the actual members of STD.STANDARD.
The bindings remain pending, just like reservations for user-defined types. -/
private def reserveStandard (library : Library) (standard : DeclId) : Result Library := do
  let pkg ← library.names.getDeclaration standard
  let some file := library.index.sources[pkg.origin.source]?
    | errorAt pkg.origin .invalidCore "missing source for STD.STANDARD"
  unless file.tree == Standard.STD.standard && file.library.toLower == "std" do
    errorAt pkg.origin .invalidCore "expected the embedded STD.STANDARD declaration"
  let mut result := library
  for (name, tid) in standardTypes do
    let [id] ← library.names.selectMember standard (.identifier (.basic name))
      | errorAt pkg.origin .invalidCore s!"expected one STD.STANDARD.{name} declaration"
    let decl ← library.names.getDeclaration id
    unless decl.kind == .type_ && decl.origin.source == pkg.origin.source do
      errorAt decl.origin .invalidCore s!"expected a type declaration for STD.STANDARD.{name}"
    let nominal := library.types[tid.index]!
    let sid := nominal.firstSubtype
    result := {result with
      bindings := result.bindings.set! id.index (some (.subtype sid))
      subtypes := result.subtypes.modify sid.index fun sub => {sub with declaration := some id}
      types := result.types.modify tid.index fun ty =>
        {ty with name := decl.name.spelling, declaration := some id}}
  return result

/-- Initialize the semantic tables for built-in interfaces or a quoted STANDARD.
Only built-in indexes need synthetic bindings for literals, operators and IEEE resolution. -/
def bootstrapStandard (index : Units.Index) : Result Library := do
  let (_, standard) ← index.standardDeclarations
  let names := index.names
  -- Reserve the fixed slots in Builtin. Source declarations supply the
  -- incomplete shapes. Only IEEE logic and universal literals need initial shapes.
  let shapes : Array TypeShape := #[
    .incomplete, .incomplete, .enumeration (Logic.all.map (fun l => .characterLiteral l.toChar)),
    .incomplete, .incomplete, .array [⟨13⟩] ⟨2⟩, .incomplete, .incomplete,
    .incomplete, .incomplete, .incomplete, .universalInteger, .universalReal]
  let mut library : Library := {
    index, names, types := shapes.mapIdx (fun index shape => {shape, firstSubtype := ⟨index⟩, baseSubtype := ⟨index⟩}),
    subtypes := (List.range shapes.size).toArray.map (fun index => {base := ⟨index⟩}),
    bindings := Array.replicate names.declarations.size none,
    pendingBodies := (List.range index.units.size).map (fun n => ⟨n⟩) }
  let intRange (left right : Int) : Constraint := .scalar {
    left := numberExpr Builtin.integer (Rat.ofInt left), right := numberExpr Builtin.integer (Rat.ofInt right), direction := .to}
  library := {library with subtypes := library.subtypes.push {base := Builtin.integer, constraint := intRange 0 2147483647}}
  library := ← reserveStandard library standard
  let logic := index.externalPackages.find? fun pkg =>
    names.declarations[pkg.index]?.any (·.name.key == "id:std_logic_1164")
  if let some pkg := logic then
    let [resolver] ← names.selectMember pkg (.identifier (.basic "resolved"))
      | errorAt {} .invalidCore "bootstrap lacks IEEE resolution function"
    let subtypes := library.subtypes.modify Builtin.logicVector.index fun s =>
      {s with constraint := .array [none]}
    library := {library with subtypes := subtypes.push {
      base := Builtin.logic, resolution := some (.function_ resolver)}}
    library := {library with subtypes := library.subtypes.push {
      base := Builtin.logicVector, constraint := .array [none],
      resolution := some (.element (.function_ resolver))}}
  for (d, position) in names.declarations.toList.zipIdx do
    let id : DeclId := ⟨position⟩
    if index.declarations.any (·.declaration == id) || index.implicitOperators.any (·.declaration == id) then continue
    if [.type_, .subtype_].contains d.kind then
      let sid : Option SubtypeId := match d.name.key with
        | "id:std_ulogic" => some ⟨2⟩
        | "id:std_ulogic_vector" => some ⟨5⟩
        | "id:std_logic" => some ⟨14⟩
        | "id:std_logic_vector" => some ⟨15⟩
        | _ => none
      let some sid := sid | errorAt d.origin .unsupported "unmodeled bootstrap type"
      library := {library with bindings := library.bindings.set! position (some (.subtype sid))}
      library := {library with subtypes := library.subtypes.modify sid.index (fun s => {s with declaration := some id})}
      if d.kind == .type_ then
        library := {library with types := library.types.modify library.subtypes[sid.index]!.base.index (fun t => {t with declaration := some id, name := d.name.spelling})}
    else if d.kind == .enumerationLiteral then
      let .resolved profile := d.signature | errorAt d.origin .invalidCore "unresolved bootstrap enumeration"
      let some type := profile.result | errorAt d.origin .invalidCore "enumeration has no type"
      let .enumeration literals := library.types[type.index]!.shape | errorAt d.origin .invalidCore "enumeration has non-enumeration type"
      let some (_, value) := literals.zipIdx.find? (fun (literal,_) => literal.key == d.name.key)
        | errorAt d.origin .invalidCore "enumeration literal not in its type"
      library := {library with bindings := library.bindings.set! position (some (.enumeration type value))}
    else if d.kind == .function_ || d.kind == .procedure then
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
