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

The resulting library retains the source units whose bodies still need analysis.
Indexes built entirely from quotations need a separate mapping from source types
to predefined type identities before this analysis can run.
-/

namespace LeanVHDL.ResolvedCore.Semantic

def numberExpr (type : TypeId) (number : Rat) (origin : Origin := {}) : Expr :=
  {type, term := .literal (.number number), staticness := .local, origin}

/-- Populate the predefined type tables for an index with built-in interfaces.
Reject source-only indexes before assigning a second identity to a predefined type. -/
def bootstrapStandard (index : Units.Index) : Result Library := do
  let (_, standard) ← index.standardDeclarations
  unless index.externalPackages.contains standard do
    let decl ← index.names.getDeclaration standard
    errorAt decl.origin .unsupported "semantic analysis of quoted STD.STANDARD is not implemented"
  let names := index.names
  let enumerated (items : List String) := TypeShape.enumeration (items.map (fun s => Names.Designator.identifier (.basic s)))
  let shapes : Array TypeShape := #[
    enumerated ["false", "true"], .enumeration [.characterLiteral '0', .characterLiteral '1'],
    .enumeration (Logic.all.map (fun l => .characterLiteral l.toChar)), .integer, .physical [],
    .array [⟨13⟩] ⟨2⟩, .enumeration ((List.range 256).map (fun n => .characterLiteral (Char.ofNat n))),
    .real, .array [⟨14⟩] ⟨6⟩, .array [⟨13⟩] ⟨1⟩,
    enumerated ["note", "warning", "error", "failure"], .universalInteger, .universalReal]
  let mut library : Library := {
    index, names, types := shapes.mapIdx (fun index shape => {shape, firstSubtype := ⟨index⟩, baseSubtype := ⟨index⟩}),
    subtypes := (List.range shapes.size).toArray.map (fun index => {base := ⟨index⟩}),
    bindings := Array.replicate names.declarations.size none,
    pendingBodies := (List.range index.units.size).map (fun n => ⟨n⟩) }
  let intRange (left right : Int) : Constraint := .scalar {
    left := numberExpr Builtin.integer (Rat.ofInt left), right := numberExpr Builtin.integer (Rat.ofInt right), direction := .to}
  library := {library with subtypes := library.subtypes.push {base := Builtin.integer, constraint := intRange 0 2147483647}}
  library := {library with subtypes := library.subtypes.push {base := Builtin.integer, constraint := intRange 1 2147483647}}
  let resolved := names.declarations.toList.zipIdx.find? (fun (d,_) => d.name.key == "id:resolved" && d.kind == .function_)
  let some (_, resolver) := resolved | errorAt {} .invalidCore "bootstrap lacks IEEE resolution function"
  library := {library with subtypes := library.subtypes.push {base := Builtin.logic, resolution := some (.function_ ⟨resolver⟩)}}
  library := {library with subtypes := library.subtypes.push {base := Builtin.logicVector, constraint := .array [none], resolution := some (.element (.function_ ⟨resolver⟩))}}
  library := {library with subtypes := library.subtypes.modify 3 (fun s => {s with constraint := intRange (-2147483648) 2147483647})}
  for array in [5,8,9] do
    library := {library with subtypes := library.subtypes.modify array (fun s => {s with constraint := .array [none]})}
  for (d, position) in names.declarations.toList.zipIdx do
    let id : DeclId := ⟨position⟩
    if index.declarations.any (·.declaration == id) || index.implicitOperators.any (·.declaration == id) then continue
    let sid : Option SubtypeId := match d.name.key with
      | "id:boolean" => some ⟨0⟩ | "id:bit" => some ⟨1⟩ | "id:std_ulogic" => some ⟨2⟩
      | "id:integer" => some ⟨3⟩ | "id:time" => some ⟨4⟩ | "id:std_ulogic_vector" => some ⟨5⟩
      | "id:character" => some ⟨6⟩ | "id:real" => some ⟨7⟩ | "id:string" => some ⟨8⟩
      | "id:bit_vector" => some ⟨9⟩ | "id:severity_level" => some ⟨10⟩
      | "id:natural" => some ⟨13⟩ | "id:positive" => some ⟨14⟩ | "id:std_logic" => some ⟨15⟩
      | "id:std_logic_vector" => some ⟨16⟩ | _ => none
    if [.type_, .subtype_].contains d.kind then
      let some sid := sid | errorAt d.origin .unsupported "unmodeled bootstrap type"
      library := {library with bindings := library.bindings.set! position (some (.subtype sid))}
      library := {library with subtypes := library.subtypes.modify sid.index (fun s => {s with declaration := some id})}
      if d.kind == .type_ then
        library := {library with types := library.types.modify library.subtypes[sid.index]!.base.index (fun t => {t with declaration := some id, name := d.name.spelling})}
    else if d.kind == .physicalUnit then
      let some scale := Standard.timeUnit? d.name.spelling | errorAt d.origin .unsupported "unmodeled bootstrap physical unit"
      library := {library with bindings := library.bindings.set! position (some (.unit Builtin.time (Rat.ofInt scale)))}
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
  let units := library.bindings.toList.zipIdx.filterMap fun (binding, n) => match binding with
    | some (.unit type scale) => if type == Builtin.time then some (PhysicalUnit.mk ⟨n⟩ scale) else none
    | _ => none
  library := {library with types := library.types.modify Builtin.time.index (fun t => {t with shape := .physical units})}
  return library

end LeanVHDL.ResolvedCore.Semantic
