/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Editor.Catalog
import LeanVHDL.ResolvedCore.Index
import LeanVHDL.ResolvedCore.Semantic.Analyze

/-!
# Resolving editor references in embedded VHDL

The compiler's declaration index supplies lexical visibility and member
scopes. Only typed analysis can choose between overloaded subprograms or
select a field from a record value. If that analysis fails, ordinary
unambiguous names can still use the declaration index.
-/

namespace LeanVHDL.Editor

open VHDLFrontEnd ResolvedCore

/-- Visibility at an exact syntax node. The same offset can start several nested nodes. -/
private abbrev Points := Std.HashMap Nat (CST.Kind × Names.Point)

/-- Lookup data shared by all references in one quotation. -/
structure Resolution where
  /-- The active quotation followed by the primary units it imports. -/
  docs : Array Document
  /-- Compiler scopes, including interface member scopes. -/
  names : Names.Environment
  /-- The actual STD.STANDARD package scope, independent of user-defined spellings. -/
  standardScope : Option ScopeId
  /-- Available when the design requires and passes declaration analysis. -/
  library : Option Semantic.Library
  /-- Statement regions and snapshots before declarative items. -/
  points : Points

/-- Scope IDs are allocated after their parents. Exclude regions from other sources,
whose byte ranges can overlap those of the active quotation. -/
private def localScopes (index : Units.Index) : Std.HashSet Nat := Id.run do
  let mut scopes := {}
  for unit in index.units do
    if unit.origin.source == 0 then scopes := scopes.insert unit.scope.index
  for scope in index.names.scopes, i in [:index.names.scopes.size] do
    if let some parent := scope.parent then
      if scopes.contains parent.index then scopes := scopes.insert i
  return scopes

/-- An initializer sees earlier declarations only. A nested statement region
takes precedence over the declaration that introduced it. -/
private def points (index : Units.Index) : Points := Id.run do
  let scopes := localScopes index
  let mut result := {}
  for site in index.declarations do
    unless scopes.contains site.visibleAt.scope.index do continue
    let some kind := site.tree.kind? | continue
    let some span := site.tree.span? | continue
    result := result.insert span.start (kind, site.visibleAt)
  for region in index.regions do
    unless scopes.contains region.scope.index do continue
    let some kind := region.tree.kind? | continue
    let some span := region.tree.span? | continue
    let point := region.statementsAt.getD (index.names.point region.scope)
    result := result.insert span.start (kind, point)
  return result

/-- Avoid typing the IEEE library for ordinary port maps and signal references. -/
def resolution (docs : Array Document) (index : Units.Index) : Resolution :=
  let needsTypes := index.names.declarations.any fun d =>
    d.origin.source < docs.size && d.origin.span.isSome && !d.predefined &&
      [.function_, .procedure, .field].contains d.kind
  let library := if needsTypes then (Semantic.analyzeIndex index).toOption else none
  let standardScope := do
    let (_, pkg) ← index.standardDeclarations.toOption
    (← index.names.declarations[pkg.index]?).memberScope
  { docs, names := (library.map (·.names)).getD index.names, standardScope, library, points := points index }

/-- Use the nearest visible scope unless this node opens its own region. -/
def Resolution.enter (r : Resolution) (point : Names.Point) (tree : CST.Tree) : Names.Point :=
  (do
    let (kind, inner) ← r.points[(← tree.span?).start]?
    guard (tree.kind? == some kind)
    return inner).getD point

/-- Retrieve a declaration by source identity, never by its spelling alone. -/
def Resolution.target? (r : Resolution) (id : DeclId) : Option Target := do
  let d ← r.names.declarations[id.index]?
  let .identifier name := d.name | none
  let doc ← r.docs[d.origin.source]?
  doc.targets[((← d.origin.span).start, name.key)]?

/-- A formal name denotes a member of the callee, even if the caller
has an object with the same spelling. -/
def Resolution.formal? (r : Resolution) (owner : DeclId) (token : CST.Token) : Option DeclId := do
  let .ok [id] := r.names.selectMember owner (.ofToken token) | none
  let d ← r.names.declarations[id.index]?
  guard ([.port, .generic_, .parameter].contains d.kind)
  return id

/-- Look through subtype checks inserted by typed analysis. -/
private partial def denotation (value : Semantic.Expr) : Option DeclId :=
  match value.term with
  | .reference id | .field _ id | .call (.declaration id) _ => some id
  | .checkSubtype _ inner | .arrayView _ inner => denotation inner
  | _ => none

/-- Use the same argument and result types as simulation to disambiguate a call. -/
def Resolution.typed? (r : Resolution) (point : Names.Point) (tree : CST.Tree)
    (procedure : Bool) (expected : Option SubtypeId) : Option DeclId := do
  let lib ← r.library
  if procedure then
    let .ok ((id, _, _), _) := Semantic.Batch.analyzeProcedureCall lib point tree | none
    return id
  let .ok (value, _) := Semantic.Batch.analyzeExpression lib point tree expected | none
  denotation value

/-- A direct assignment supplies context for functions overloaded on result type. -/
def Resolution.assignedType? (r : Resolution) (point : Names.Point) (tree : CST.Tree) :
    Option SubtypeId := do
  let lib ← r.library
  let lhs ← View.child? .name tree
  let .ok (value, _) := Semantic.Batch.analyzeExpression lib point lhs | none
  value.subtype

end LeanVHDL.Editor
