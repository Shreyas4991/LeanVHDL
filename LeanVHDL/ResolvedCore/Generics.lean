/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.SourceView
import LeanVHDL.ResolvedCore.Units

/-!
# Generic association lists

Package, entity and subprogram instances share the same ordering and defaulting
rules. This pass pairs the original syntax with individual formals. Name lookup
and type checking happen later, once each formal has a declaration identity.
-/

namespace LeanVHDL.ResolvedCore.Generics

open VHDLFrontEnd Names

/-- One generic after expanding grouped constant declarations. -/
structure Formal where
  /-- The identifier or operator that can appear before an association arrow. -/
  token : CST.Token
  /-- Interface syntax, including the default if one was supplied. -/
  tree : CST.Tree
  /-- The actual from the caller. Missing and open arguments use the default. -/
  actual : Option CST.Tree := none
  /-- The complete association, retained for ordinary object generic elaboration. -/
  association : Option CST.Tree := none
  deriving Inhabited

/-- Keep operator symbols intact when collecting interface subprograms. -/
private def formals (clause : CST.Tree) : List Formal := Id.run do
  let mut result := []
  for parameters in View.children .parameterList clause do
    for item in View.children .interfaceDecl parameters do
      let tree := (View.nodes item |>.find? fun child =>
        [some .interfaceType, some .interfaceSubprogram, some .interfacePackage].contains
          child.kind?).getD item
      let tokens := (View.child? .identifierList item).map CST.Tree.tokens |>.getD
        (View.directTokens tree)
      for token in tokens do
        if [.identifier, .extendedIdentifier, .string].contains token.kind then
          result := {token, tree : Formal} :: result
  return result.reverse

/-- Associate each actual once. An explicit open still occupies its position. -/
def associate (source : Nat) (clause instanceTree : CST.Tree) : Result (List Formal) := do
  let mut ordered := formals clause
  let some mapping := View.child? .genericMap instanceTree | return ordered
  let items ← View.required source .associationList mapping
  let mut assigned := []
  let mut named := false
  for argument in View.children .association items do
    let origin := View.origin source argument
    let expressions := View.children .expression argument
    let index ← if View.hasToken "=>" argument then do
      named := true
      let some name := expressions.head? | errorAt origin .typeMismatch "missing generic name"
      let [token] := name.tokens | errorAt origin .typeMismatch "expected a generic designator"
      let some (_, i) := ordered.zipIdx.find? fun (f, _) =>
        (Designator.ofToken f.token).key == (Designator.ofToken token).key
        | errorAt origin .unresolvedName "unknown generic formal"
      pure i
    else do
      if named then errorAt origin .typeMismatch "positional generic follows a named association"
      pure assigned.length
    let some formal := ordered[index]? | errorAt origin .typeMismatch "too many generic actuals"
    if assigned.contains index then errorAt origin .duplicate "duplicate generic association"
    assigned := index :: assigned
    let formal := {formal with association := some argument}
    ordered := ordered.set index formal
    unless argument.tokens.getLast?.any (·.canonical == "open") do
      let some actual := (View.nodes argument).getLast? | errorAt origin .typeMismatch "missing generic actual"
      if actual.kind? == some .subtypeIndication && formal.tree.kind? != some .interfaceType then
        errorAt origin .typeMismatch "subtype indication requires a generic type formal"
      ordered := ordered.set index {formal with actual := some actual}
  return ordered

/-- A header with a map already denotes a concrete declaration. -/
def uninstantiated (tree : CST.Tree) : Bool :=
  (View.child? .genericClause tree).isSome && (View.child? .genericMap tree).isNone

/-- Only interface types, packages and subprograms require specialization.
Ordinary constant generics continue through the existing elaborator. -/
def requiresBinding (tree : CST.Tree) : Bool :=
  (View.child? .genericClause tree).any fun clause =>
    (formals clause).any (·.tree.kind? != some .interfaceDecl)

/-- Remove nonobject associations after binding, retaining source order and
the original syntax of each remaining object association. -/
def objectMap (source : Nat) (template instanceTree : CST.Tree) : Result CST.Tree := do
  let clause ← View.required source .genericClause template
  let ordered ← associate source clause instanceTree
  let objects := ordered.filterMap fun f =>
    if f.tree.kind? == some .interfaceDecl then f.association else none
  let items := (View.child? .genericMap instanceTree).bind (View.child? .associationList)
  let original := items.map (View.children .association) |>.getD []
  return .node .genericMap [.node .associationList (original.filter objects.contains)]

/-- The declarations of an instance exclude the template's generic header. -/
def contents (tree : CST.Tree) : CST.Tree :=
  match tree with
  | .node kind children => .node kind (children.filter fun child =>
      child.kind? != some .genericClause && child.kind? != some .genericMap)
  | other => other

/-- Follow named subtype indications to compare the base declarations in a
signature. A signature may select an interface type through the candidate
itself, before generic association supplies a concrete subtype. -/
private def baseMark (index : Units.Index) (candidate : DeclId) (point : Point)
    (mark : CST.Tree) : Option DeclId := do
  let env := index.names
  let template ← env.declarations[candidate.index]?
  let parts := mark.tokens.filterMap fun token =>
    if token.text == "." then none else some (Designator.ofToken token)
  let mut id ← match parts.reverse with
    | name :: owner :: _ =>
      if owner.key == template.name.key then do
        let [id] ← (env.selectMember candidate name).toOption | none
        pure id
      else do
        let [id] ← (env.resolveSelected point parts).toOption | none
        pure id
    | _ => do
      let [id] ← (env.resolveSelected point parts).toOption | none
      pure id
  for _ in [:env.declarations.size] do
    let d ← env.declarations[id.index]?
    if d.kind == .type_ then return id
    guard (d.kind == .subtype_)
    let some site := index.declarations.find? (·.declaration == id) | return id
    let some indication := View.child? .subtypeIndication site.tree | return id
    let name ← (View.children .name indication).getLast?
    let path := (name.tokens.takeWhile (·.text != "(")).filterMap fun token =>
      if token.text == "." then none else some (Designator.ofToken token)
    let [base] ← (env.resolveSelected site.visibleAt path).toOption | none
    id := base
  none

/-- Select a template by its original parameter and result profile. The
actuals following the signature never participate in overload selection. -/
def matchesSignature (index : Units.Index) (candidate : DeclId) (caller : Point)
    (signature : CST.Tree) : Bool := Id.run do
  let some decl := index.names.declarations[candidate.index]? | return false
  let some scope := decl.memberScope | return false
  let some spec := index.declarations.find? (·.declaration == candidate) | return false
  let function := View.hasToken "function" spec.tree
  if function != View.hasToken "return" signature then return false
  let mut marks := []
  for group in View.children .parameterList spec.tree do
    for formal in View.children .interfaceDecl group do
      let some ids := View.child? .identifierList formal | return false
      let some subtype := View.child? .subtypeIndication formal | return false
      marks := marks ++ List.replicate (View.identifiers ids).length subtype
  if function then
    let some subtype := View.child? .subtypeIndication spec.tree | return false
    marks := marks ++ [subtype]
  let requested := View.children .name signature
  if marks.length != requested.length then return false
  for mark in marks, actual in requested do
    let some name := (View.children .name mark).getLast? | return false
    let some required := baseMark index candidate (index.names.point scope) name | return false
    if baseMark index candidate caller actual != some required then return false
  return true

end LeanVHDL.ResolvedCore.Generics
