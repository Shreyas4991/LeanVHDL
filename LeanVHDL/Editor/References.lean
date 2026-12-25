/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Editor.LanguageHelp
import LeanVHDL.Editor.Resolution

/-!
# Navigation through embedded designs

Each link gives one token a hover and, where available, a declaration location.
Named associations cross a scope boundary. Their formal names belong to
the selected interface and their actual expressions belong to the caller.
-/

namespace LeanVHDL.Editor

open VHDLFrontEnd ResolvedCore

/-- The information attached to one token in the active quotation. -/
structure Link where
  /-- Occurrence in the active quotation. -/
  token : CST.Token
  /-- Hover contents rendered by the Lean language server. -/
  markdown : String
  /-- Only declarations with a known source location support navigation. -/
  location : Option Lean.DeclarationLocation := none

/-- Attach the same declaration to the defining identifier and its uses. -/
private def declaredLink (token : CST.Token) (target : Target) : Link :=
  {token, markdown := target.symbol.markdown, location := some target.location}

/-- A keyword still has a meaning when an imported interface is unavailable. -/
private partial def keywords (tree : CST.Tree) (out : Array Link) : Array Link := Id.run do
  let .node kind children := tree | return out
  let mut out := out
  for child in children do
    match child with
    | .node .. => out := keywords child out
    | .token token =>
      if let some markdown := keywordHelp? kind token then out := out.push {token, markdown}
  return out

/-- A library prefix describes the selected primary unit. A longer name
such as `work.pkg.f` links `work` to the package and `f` to its own declaration. -/
private def libraryLink (r : Resolution) (id : DeclId) (token : CST.Token)
    (member : Option CST.Token) : Link := Id.run do
  let markdown := match token.canonical with
    | "work" => "`work` denotes the current working library."
    | "std" => "`std` contains the predefined VHDL packages."
    | "ieee" => "`ieee` contains the IEEE logic and arithmetic packages."
    | _ => "Design library containing the selected unit."
  let some member := member | return {token, markdown}
  let .ok [unit] := r.names.selectMember id (.ofToken member) | return {token, markdown}
  let some target := r.target? unit | return {token, markdown}
  let symbol := {target.symbol with owner := token.text}
  return {token, markdown := symbol.markdown ++ "\n\n" ++ markdown, location := some target.location}

/-- Predefined identifiers get help only when the design resolves them to
STD.STANDARD. A local object with the same spelling keeps its own documentation. -/
private def emit (r : Resolution) (token : CST.Token) (id : DeclId)
    (member : Option CST.Token := none) : StateM (Array Link) Unit := do
  let some decl := r.names.declarations[id.index]? | return
  if decl.kind == .library then
    modify (·.push (libraryLink r id token member))
  else if let some target := r.target? id then
    modify (·.push (declaredLink token target))
  else if r.standardScope == some decl.scope then
    if let some markdown := standardHelp? token.canonical then
      modify (·.push {token, markdown})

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
    if let some decl := id then emit r token decl parts[head.length]?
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
  match target with
  | some decl => modify (·.push (declaredLink token decl))
  | none => modify (·.push {token, markdown := "No unique VHDL declaration is available for this formal."})

/-- Descend through syntax, carrying the active interface through an association
list only. An explicit architecture selector is not a caller expression. -/
private partial def walk (r : Resolution) (point : Names.Point) (tree : CST.Tree)
    (owner : Option DeclId := none) (procedure := false) (expected : Option SubtypeId := none) :
    StateM (Array Link) Unit := do
  let point := r.enter point tree
  let children := View.nodes tree
  match tree.kind? with
  | some .physicalLiteral =>
    for token in View.directTokens tree do
      if identifier token then
        if let .ok id := r.names.lookupOne point (.ofToken token) then emit r token id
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
  let named := current.targets.valuesArray.map fun target => declaredLink target.symbol.token target
  let declarations := keywords current.file.tree named
  let docs := dependencies catalog current
  let .ok index := indexFiles (docs.toList.map (·.file)) | return declarations
  let r := resolution docs index
  let visit : StateM (Array Link) Unit := do
    for unit in index.units do
      if unit.origin.source == 0 then unitLinks r unit
  return (visit.run declarations).2

end LeanVHDL.Editor
