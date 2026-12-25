/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Signals

/-!
# External names in the elaborated hierarchy

An external name is a view of an existing object. A pathname walks
elaborated regions by declaration identity, including generate indices and
component bindings. Resolving a name never allocates a second signal or
copies its current value.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent.External

/-- A library or local package uses storage in its enclosing instance. -/
private structure Place where
  owner : InstanceId
  members : Option ScopeId := none

/-- Neither a process nor an implicit component interface counts as a
concurrent region when interpreting a relative pathname. -/
private def enclosing (d : Design) (start : InstanceId) (origin : Origin) : Result InstanceId := do
  let mut owner := start
  for _ in [:d.instances.size] do
    let inst := d.instances[owner.index]!
    unless inst.kind matches .component _ | .process_ do return owner
    let some parent := inst.parent | break
    owner := parent
  errorAt origin .invalidBinding "no enclosing concurrent region"

/-- Recover a child label from its source statement without parsing a
display path. For a component, descend through the hidden interface. -/
private def child? (d : Design) (id : InstanceId) (name : Names.Designator)
    (index : Option (TypeId × Value)) : Option InstanceId := do
  let inst ← d.instances[id.index]?
  guard (!(inst.kind matches .process_ | .unbound _))
  let ref ← inst.source
  let region ← d.program.regions.find? (·.scope == ref.scope)
  let label ← (← region.statements[ref.position]?).label
  let lib := d.program.behavior.library
  guard ((← lib.names.declarations[label.index]?).name.key == name.key)
  guard (inst.generateValue == index.map Prod.snd)
  if let some (type, _) := index then
    let param ← inst.objects.head?
    let base := (← d.objects[param.index]?).subtype.type.template
    guard (base == type || (type == Builtin.universalInteger && integral lib base))
  if inst.kind matches .component _ then inst.children.head? else some id

/-- Select a package by the declaration exported by the current region. -/
private def packageScope? (d : Design) (place : Place) (name : Names.Designator) : Option ScopeId := do
  let inst := d.instances[place.owner.index]!
  let env := d.program.behavior.library.names
  let scopes := place.members.map (fun x => [x]) |>.getD inst.scopes
  let candidates := scopes.flatMap fun s => env.scopes[s.index]!.declarations
  let id ← candidates.find? fun id =>
    let decl := env.declarations[id.index]!
    decl.kind == .package_ && decl.name.key == name.key
  let scope ← env.declarations[id.index]!.memberScope
  guard ((inst.packages ++ inst.libraryPackages).any (·.1 == scope))
  return scope

/-- Find the appropriate starting region, consuming the entity name
only for an absolute pathname. -/
private def start (d : Design) (owner : InstanceId) (ext : ExternalName) (origin : Origin) :
    Result (Place × List (Names.Designator × Option Expr)) := do
  let env := d.program.behavior.library.names
  match ext.anchor with
  | .absolute =>
    let (name, none) :: rest := ext.steps | errorAt origin .invalidBinding "absolute name requires the root entity"
    let .entity top _ := d.instances[d.root.index]!.kind | errorAt origin .invalidCore "missing root entity"
    unless env.declarations[top.index]!.name.key == name.key do
      errorAt origin .invalidBinding "external path names a different root entity"
    return ({owner := d.root}, rest)
  | .package_ lib =>
    let scope := env.declarations[lib.index]!.memberScope
    return ({owner := d.root, members := scope}, ext.steps)
  | .relative levels =>
    let mut current ← enclosing d owner origin
    let mut package := if env.scopes[ext.point.scope.index]!.kind == .package_ then
        some ext.point.scope else none
    for _ in [:levels] do
      if let some scope := package then
        package := env.scopes[scope.index]!.parent.filter fun p => env.scopes[p.index]!.kind == .package_
      else
        let some parent := d.instances[current.index]!.parent
          | errorAt origin .invalidBinding "external path climbs above the root"
        current ← enclosing d parent origin
    return ({owner := current, members := package}, ext.steps)

/-- Evaluate static indices in the caller's environment. Resolve the
object only among members of the final region. -/
private def locate (d : Design) (owner : InstanceId) (ext : ExternalName) (origin : Origin) :
    Result ObjectId := do
  let (base, steps) ← start d owner ext origin
  let mut place := base
  for (name, idx) in steps do
    if idx.isNone then
      if let some scope := packageScope? d place name then
        place := {place with members := some scope}
        continue
    let index ← idx.mapM fun e => do return (e.type, ← evaluate d owner e)
    let children := if place.members.isSome then [] else d.instances[place.owner.index]!.children
    let [id] := children.filterMap (child? d · name index)
      | errorAt origin .invalidBinding s!"external region '{name.spelling}' is absent or not yet elaborated"
    place := {owner := id}
  let inst := d.instances[place.owner.index]!
  let objects := inst.objects.filter fun id =>
    let obj := d.objects[id.index]!
    let decl := d.program.behavior.library.names.declarations[obj.declaration.index]!
    decl.name.key == ext.name.key &&
      (place.members.map (· == decl.scope)).getD (inst.scopes.contains decl.scope)
  let [id] := objects | errorAt origin .invalidBinding s!"external object '{ext.name.spelling}' is unavailable"
  return id

/-- Resolve once per owner, before an alias or initializer consumes the
reference. An unconstrained array view inherits the object's actual bounds. -/
def bind (d : Design) (owner : InstanceId) (ext : ExternalName) : Result Design := do
  let lib := d.program.behavior.library
  let origin := lib.names.declarations[ext.proxy.index]!.origin
  let id ← locate d owner ext origin
  let obj := d.objects[id.index]!
  if d.limits.deniedBindings.contains (ext.proxy, obj.declaration) then
    errorAt origin .invalidBinding "external object access denied"
  let .object view ← Behavior.binding lib ext.proxy | errorAt origin .invalidCore "missing external object view"
  let class_ := if obj.class_ == .generic_ then ObjectClass.constant else obj.class_
  unless class_ == view.class_ do errorAt origin .typeMismatch "external object class mismatch"
  let subtype ← specialize d owner view.subtype (some obj.subtype)
  unless compatible d.limits.maxDepth subtype obj.subtype && subtype.scalarRange == obj.subtype.scalarRange do
    errorAt origin .typeMismatch "external object type or bounds mismatch"
  return {d with instances := d.instances.modify owner.index fun inst =>
    {inst with externalObjects := (ext.proxy, id) :: inst.externalObjects}}

end LeanVHDL.ResolvedCore.Semantic.Concurrent.External
