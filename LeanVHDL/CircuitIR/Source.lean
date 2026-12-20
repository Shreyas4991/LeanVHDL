/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.CircuitIR.Basic
import LeanVHDL.ResolvedCore.Semantic.Concurrent.Validate

/-!
# Linking circuit components to VHDL instances

A `Snapshot` collects the source information for one instance in a checked hierarchy.
`capture` gathers the component's declarations, objects, generics and ports while keeping
the design that gives their identifiers meaning.

Circuit extraction uses this information to preserve names, origins and subtype bounds on
the generated interfaces.
-/

namespace LeanVHDL.CircuitIR
open ResolvedCore
namespace Source
open Semantic.Concurrent

structure Snapshot where
  resolved : CheckedDesign
  owner : InstanceId
  info : ComponentInfo
  ports : Array PortInfo

private def invalid (message : String) : Result α :=
  .error [{code := .invalidCore, message, origin := {}}]

private def objectInfo (design : Semantic.Concurrent.Design) (id : ObjectId) :
    Result ObjectInfo := do
  let some object := design.objects[id.index]? | invalid "missing source object"
  let library := design.program.behavior.library
  let declaration ← library.names.getDeclaration object.declaration
  let some (.object binding) := library.bindings[object.declaration.index]?.join
    | invalid "missing source object binding"
  return {id, declaration, binding, object}

private def statement? (design : Semantic.Concurrent.Design) (node : Semantic.Concurrent.Instance) :
    Option Statement := do
  let reference ← node.source
  let region ← design.program.regions.find? (·.scope == reference.scope)
  region.statements[reference.position]?

/-- Includes ports, generics and local objects, with their original declaration
records, elaborated subtypes, values and actual expressions. The source tables
remain available through `resolved`, so all IDs keep their interpretation. -/
def capture (checked : CheckedDesign) (owner : InstanceId) : Result Snapshot := do
  let design := checked.design
  let some node := design.instances[owner.index]? | invalid "missing source instance"
  let library := design.program.behavior.library
  let objects ← node.objects.toArray.mapM (objectInfo design)
  let (entity, architecture, fallbackOrigin) ← match node.kind with
    | .entity entity architecture => do
      let e ← library.names.getDeclaration entity
      let a ← library.names.getDeclaration architecture
      pure (e.name.spelling, a.name.spelling, e.origin)
    | .component component | .unbound component => do
      let c ← library.names.getDeclaration component
      pure (c.name.spelling, "", c.origin)
    | _ => pure ("", "", {})
  let statement := statement? design node
  let label ← match statement.bind (·.label) with
    | some id => pure (← library.names.getDeclaration id).name.spelling
    | none => pure (if entity.isEmpty then node.path else entity)
  let info : ComponentInfo := {
    label, path := node.path, entity, architecture,
    origin := statement.map (·.origin) |>.getD fallbackOrigin,
    source := some (owner, node), objects }
  let mut ports := #[]
  for entry in objects do
    if entry.declaration.kind != .port then continue
    let subtype := entry.object.subtype
    let some nominal := library.types[subtype.type.template.index]?
      | invalid "missing source port type"
    let typeName ← match (library.subtypes[subtype.template.index]?).bind (·.declaration) with
      | some id => pure (← library.names.getDeclaration id).name.spelling
      | none => pure nominal.name
    ports := ports.push {
      name := entry.declaration.name.spelling, typeName, mode := entry.binding.mode,
      path := node.path ++ "." ++ entry.declaration.name.spelling,
      origin := entry.declaration.origin, source := some entry.id, subtype := some subtype }
  return {resolved := checked, owner, info, ports}

end Source
end LeanVHDL.CircuitIR
