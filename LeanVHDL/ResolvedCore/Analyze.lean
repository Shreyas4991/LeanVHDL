/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.Standard.Scalar
import LeanVHDL.ResolvedCore.Index

/-!
# Scalar design units and port interfaces

The scalar analyzer collects entities and architectures from parsed design files. It
resolves the context and visible standard types of each entity's ports, producing an
`Analysis` that can serve several top-level selections.

Instance-specific names and statements are resolved when the elaborator visits each
architecture.
-/

namespace LeanVHDL.ResolvedCore
open VHDLFrontEnd

structure Import where
  packageName : String
  member : Option String := none
  deriving Repr, BEq, Inhabited

structure Visibility where
  libraries : List String := ["std", "work"]
  imports : List Import := []
  deriving Repr, BEq, Inhabited

def Visibility.visible (context : Visibility) (packageName name : String) : Bool :=
  packageName == "std.standard" || context.imports.any fun item =>
    item.packageName == packageName && (item.member.isNone || item.member == some name)

def Visibility.merge (parent child : Visibility) : Visibility :=
  { libraries := (parent.libraries ++ child.libraries).eraseDups,
    imports := (parent.imports ++ child.imports).eraseDups }

def resolveContext (source : Nat) (tree : CST.Tree) (base : Visibility := {}) : Result Visibility := do
  let mut context := base
  for clause in View.nodes tree do
    if clause.kind? == some .libraryClause then
      for name in View.children .name clause do
        let key := View.text name
        if !["ieee", "std", "work"].contains key then
          return ← errorAt (View.origin source name) .unknownLibrary s!"unsupported library '{key}'"
        context := { context with libraries := (context.libraries ++ [key]).eraseDups }
    else if clause.kind? == some .useClause then
      for name in View.children .name clause do
        match (View.text name).splitOn "." with
        | [library, pkg, member] =>
          if !context.libraries.contains library then
            return ← errorAt (View.origin source name) .unknownLibrary s!"library '{library}' is not visible"
          let fullName := library ++ "." ++ pkg
          if !Standard.packages.any (fun p => p.name == fullName) then
            return ← errorAt (View.origin source name) .unknownPackage s!"unknown package '{fullName}'"
          context := { context with imports := context.imports ++
            [{ packageName := fullName, member := if member == "all" then none else some member }] }
        | _ => return ← errorAt (View.origin source name) .unsupported "expected library.package.member in use clause"
    else return ← errorAt (View.origin source clause) .unsupported "context references are not implemented in the resolved core"
  return context

/-- Resolve a scalar subtype only when it has no explicit resolution indication. -/
def resolveSubtype (source : Nat) (context : Visibility) (tree : CST.Tree) : Result SubtypeDecl := do
  if (View.child? .elementResolution tree).isSome then
    return ← errorAt (View.origin source tree) .unsupported "element resolution requires composite analysis"
  let names := View.children .name tree
  let [name] := names
    | errorAt (View.origin source tree) .unsupported "explicit resolution indications are not implemented"
  if !(name.find .appliedName).isEmpty || !(name.find .attributeName).isEmpty then
    return ← errorAt (View.origin source tree) .unsupported "constrained arrays and composite subtype indications are not implemented"
  let key := View.text name
  let short := (key.splitOn ".").getLast!
  let some subtype := Standard.subtypes.find? (fun s => s.name == short)
    | errorAt (View.origin source tree) .unresolvedName s!"unknown or unsupported type '{key}'"
  let pkg := Standard.packageFor subtype.base
  if key != short then
    if key != pkg ++ "." ++ short then
      return ← errorAt (View.origin source tree) .unresolvedName s!"unknown type '{key}'"
    let library := (pkg.splitOn ".").head!
    if !context.libraries.contains library then
      return ← errorAt (View.origin source tree) .unknownLibrary s!"library '{library}' is not visible"
  else if !context.visible pkg short then
    return ← errorAt (View.origin source tree) .unresolvedName s!"type '{short}' is not visible"
  if View.hasToken "range" tree then
    return ← errorAt (View.origin source tree) .unsupported "user subtype range constraints are not implemented"
  return subtype

structure PortSpec where
  name : Identifier
  mode : PortMode
  subtype : SubtypeDecl
  initial : Option CST.Tree
  origin : Origin
  deriving Repr, Inhabited

def readPorts (source : Nat) (context : Visibility) (tree : CST.Tree) : Result (List PortSpec) := do
  if (View.child? .genericClause tree).isSome then
    return ← errorAt (View.origin source tree) .unsupported "generic interfaces are not implemented in the resolved core"
  let some clause := View.child? .portClause tree | return []
  let parameters ← View.required source .parameterList clause
  let mut ports := []
  for item in View.children .interfaceDecl parameters do
    let names ← View.required source .identifierList item
    let type ← View.required source .subtypeIndication item
    let subtype ← resolveSubtype source context type
    let mode ← if View.hasToken "out" item then pure PortMode.out
      else if View.hasToken "inout" item then pure .inout
      else if View.hasToken "buffer" item then pure .buffer
      else if View.hasToken "linkage" item then
        errorAt (View.origin source item) .unsupported "linkage ports are not implemented"
      else pure .in_
    if ["variable", "constant", "file", "bus"].any (fun key => View.hasToken key item) then
      return ← errorAt (View.origin source item) .unsupported "expected an ordinary signal port"
    for name in View.identifiers names do
      if ports.any (fun (port : PortSpec) => port.name.key == name.key) then
        return ← errorAt (View.origin source names) .duplicate s!"duplicate port '{name.spelling}'"
      ports := ports ++ [{
        name, mode, subtype, initial := View.child? .expression item,
        origin := View.origin source item }]
  return ports

structure EntityUnit where
  name : Identifier
  library : String
  context : Visibility
  ports : List PortSpec
  tree : CST.Tree
  origin : Origin
  deriving Repr, Inhabited

structure ArchitectureUnit where
  name : Identifier
  entity : Identifier
  library : String
  context : Visibility
  tree : CST.Tree
  origin : Origin
  deriving Repr, Inhabited

/-- Scalar interface analysis retained while the general source index gains typing passes. -/
structure Analysis where
  sources : Array SourceFile
  entities : Array EntityUnit
  architectures : Array ArchitectureUnit
  unitIndex : Units.Index
  deriving Repr, Inhabited

/-- Compatibility scalar analysis: type-check entity interfaces and collect the general
declaration index. Architecture/process bodies are still resolved per instance. -/
def analyze (files : List SourceFile) : Result Analysis := do
  let mut entities : Array EntityUnit := #[]
  let mut architectures : Array ArchitectureUnit := #[]
  for source in [:files.length] do
    let file := files[source]!
    if file.library.toLower != "work" then
      return ← errorAt ⟨source, none⟩ .unsupported "only the working design library is implemented"
    if file.tree.kind? != some .designFile then
      return ← errorAt (View.origin source file.tree) .unsupported "expected a complete design-file CST"
    for unit in View.children .designUnit file.tree do
      let contextTree ← View.required source .contextClause unit
      let context ← resolveContext source contextTree
      let bodies := (View.nodes unit).filter (fun t => t.kind? != some .contextClause)
      let [body] := bodies | errorAt (View.origin source unit) .unsupported "expected one library unit"
      let name ← View.firstIdentifier source body
      View.checkEndName source name body
      if body.kind? == some .entityDecl then
        if entities.any (fun e => e.name.key == name.key) then
          return ← errorAt (View.origin source body) .duplicate s!"duplicate entity '{name.spelling}'"
        for child in View.nodes body do
          if child.kind? != some .portClause && child.kind? != some .genericClause then
            return ← errorAt (View.origin source child) .unsupported "entity declarations/statements beyond the interface are not implemented"
        entities := entities.push {
          name, library := "work", context, ports := ← readPorts source context body,
          tree := body, origin := View.origin source body }
      else if body.kind? == some .architectureBody then
        let entityName ← View.required source .name body
        let [entity] := View.identifiers entityName
          | errorAt (View.origin source entityName) .unsupported "expected an entity identifier"
        if architectures.any (fun a => a.name.key == name.key && a.entity.key == entity.key) then
          return ← errorAt (View.origin source body) .duplicate s!"duplicate architecture '{name.spelling}'"
        architectures := architectures.push {
          name, entity, library := "work", context, tree := body, origin := View.origin source body }
      else return ← errorAt (View.origin source body) .unsupported "user packages and configurations are not implemented in the resolved core"
  for architecture in architectures do
    if !entities.any (fun entity => entity.name.key == architecture.entity.key) then
      return ← errorAt architecture.origin .unresolvedName s!"architecture refers to unknown entity '{architecture.entity.spelling}'"
  return {sources := files.toArray, entities, architectures, unitIndex := ← indexFiles files}

end LeanVHDL.ResolvedCore
