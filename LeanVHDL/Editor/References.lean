/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Editor.Resolution

/-!
# Navigation through embedded designs

Each link pairs a token in the current quotation with its declaration.
Named associations cross a scope boundary. Their formal names belong to
the selected interface and their actual expressions belong to the caller.
-/

namespace LeanVHDL.Editor

open VHDLFrontEnd ResolvedCore

/-- A token to annotate with a hover and a go-to-definition location. -/
structure Link where
  /-- Occurrence in the active quotation. -/
  token : CST.Token
  /-- Source declaration, possibly in an imported Lean module. A missing
  target marks a formal whose interface could not be resolved. -/
  target : Option Target

/-- Only links with a concrete target in a Lean source file can be displayed. -/
private def emit (r : Resolution) (token : CST.Token) (id : DeclId) :
    StateM (Array Link) Unit := do
  if let some target := r.target? id then
    modify (·.push ⟨token, target⟩)

/-- Select only the head of a call or indexed name. Arguments are traversed separately. -/
private def path (tree : CST.Tree) : List CST.Token :=
  (tree.tokens.takeWhile fun t => identifier t || t.text == ".").filter identifier

/-- Resolve each part of a qualified name. Only the complete name can use
the type of a call or a selected field. -/
private def resolveName (r : Resolution) (point : Names.Point) (tree : CST.Tree)
    (procedure := false) (expected : Option SubtypeId := none) :
    StateM (Array Link) (Option DeclId) := do
  let parts := path tree
  let mut head := []
  let mut result := none
  for token in parts do
    head := head ++ [Names.Designator.ofToken token]
    let id := match r.names.resolveSelected point head with
      | .ok [id] => some id
      | _ => if head.length == parts.length then r.typed? point tree procedure expected else none
    if let some decl := id then emit r token decl
    result := id
  return result

/-- Supply assignment context only to a whole right-hand side. Propagating
it to arbitrary subexpressions could choose an unrelated overload. -/
private def expectedType (r : Resolution) (point : Names.Point) (tree : CST.Tree)
    (expected : Option SubtypeId) : Option SubtypeId :=
  match tree.kind? with
  | some .signalAssignment | some .variableAssignment => r.assignedType? point tree
  | some .expression | some .parenthesizedExpr | some .waveform | some .waveformElement => expected
  | _ => none

/-- Resolve a simple formal identifier. A conversion or slice needs additional
type information and must not accidentally resolve in the caller's scope. -/
private def formal (r : Resolution) (owner : Option DeclId) (tree : CST.Tree) :
    StateM (Array Link) Unit := do
  let [token] := tree.tokens | return
  unless identifier token do return
  let target := do
    let id ← r.formal? (← owner) token
    r.target? id
  modify (·.push ⟨token, target⟩)

/-- Descend through syntax, carrying the active interface through an association
list only. An explicit architecture selector is not a caller expression. -/
private partial def walk (r : Resolution) (point : Names.Point) (tree : CST.Tree)
    (owner : Option DeclId := none) (procedure := false) (expected : Option SubtypeId := none) :
    StateM (Array Link) Unit := do
  let point := r.enter point tree
  let children := View.nodes tree
  match tree.kind? with
  | some .instantiation =>
    let some name := View.child? .name tree | return
    let callee ← resolveName r point name
    for child in children do
      if child.kind? != some .name then walk r point child callee
  | some .name =>
    let callee ← resolveName r point tree procedure expected
    for child in children do walk r point child callee
  | some .association =>
    if View.hasToken "=>" tree then
      if let lhs :: rhs := children then
        formal r owner lhs
        for child in rhs do walk r point child
    else
      for child in children do walk r point child
  | some .portMap | some .genericMap | some .associationList | some .appliedName =>
    for child in children do walk r point child owner
  | _ =>
    let expected := expectedType r point tree expected
    for child in children do
      let context := if child.kind? == some .name && tree.kind? != some .expression then none
        else expected
      walk r point child none (tree.kind? == some .procedureCall) context

/-- An architecture's primary is selected by the library index, independent
of what its own local declarations make visible. -/
private def unitLinks (r : Resolution) (unit : Units.IndexedUnit) : StateM (Array Link) Unit := do
  let point := r.enter (r.names.point unit.scope) unit.tree
  walk r (r.names.point unit.contextScope) unit.context
  for child in View.nodes unit.tree do
    if child.kind? == some .name && unit.tree.kind? == some .architectureBody then
      if let some id := unit.primary then
        if let some token := (path child).getLast? then emit r token id
    else
      walk r point child

/-- Retain declaration hovers when editing an incomplete library. Editor
resolution never produces a diagnostic or changes the simulation inputs. -/
def links (catalog : Catalog) (current : Document) : Array Link := Id.run do
  let declarations : Array Link := current.targets.valuesArray.map fun target => ⟨target.symbol.token, some target⟩
  let docs := dependencies catalog current
  let .ok index := indexFiles (docs.toList.map (·.file)) | return declarations
  let r := resolution docs index
  let visit : StateM (Array Link) Unit := do
    for unit in index.units do
      if unit.origin.source == 0 then unitLinks r unit
  return (visit.run declarations).2

end LeanVHDL.Editor
