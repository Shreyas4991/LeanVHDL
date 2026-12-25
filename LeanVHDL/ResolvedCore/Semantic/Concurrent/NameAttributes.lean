/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Model

/-!
# Predefined name attributes in an elaborated design

PATH_NAME identifies the declaration through enclosing regions. INSTANCE_NAME
additionally identifies the selected entity and architecture at each binding.
Both use source names, independent of the simulator's display paths.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent.NameAttributes

/-- Recover a source label. Anonymous processes contribute an empty segment. -/
private def label (d : Design) (inst : Instance) : String := Id.run do
  let some ref := inst.source | return ""
  let some region := d.program.regions.find? (·.scope == ref.scope) | return ""
  let some id := region.statements[ref.position]?.bind (·.label) | return ""
  return d.program.behavior.library.names.declarations[id.index]!.name.simpleName

/-- The extra component interface is implicit and contributes no segment. -/
private def segment (d : Design) (inst : Instance) (full : Bool) : Option String := Id.run do
  let env := d.program.behavior.library.names
  match inst.kind with
  | .component _ | .unbound _ => return none
  | .entity e a =>
    let entity := env.declarations[e.index]!.name.simpleName
    let arch := env.declarations[a.index]!.name.simpleName
    let some parent := inst.parent | return some (if full then s!"{entity}({arch})" else entity)
    let caller := d.instances[parent.index]!
    let name := if caller.kind matches .component _ then label d caller else label d inst
    return some (if full then s!"{name}@{entity}({arch})" else name)
  | .generate =>
    let name := label d inst
    if let some v := inst.generateValue then
      if let some n := rank? v then return some s!"{name}({n})"
    return some name
  | _ => return some (label d inst)

/-- Extract the declared type mark without a resolution indication or
an index constraint. A signature retains NATURAL even though the base
type used for overload resolution is INTEGER. -/
private def mark? (tree : VHDLFrontEnd.CST.Tree) : Option String := do
  let indication ← View.child? .subtypeIndication tree
  let mark ← (View.children .name indication).getLast?
  return String.join ((mark.tokens.takeWhile (·.text != "(")).map (·.canonical))

/-- Format the parameter and result marks of one subprogram in source
order. A grouped declaration contributes one mark for each formal. -/
private def signature (tree : VHDLFrontEnd.CST.Tree) : String := Id.run do
  let mut marks := []
  if let some params := View.child? .parameterList tree then
    for formal in View.children .interfaceDecl params do
      let some mark := mark? formal | continue
      let some ids := View.child? .identifierList formal | continue
      marks := marks ++ List.replicate (View.identifiers ids).length mark
  let result := match mark? tree with
    | some name => (if marks.isEmpty then "" else " ") ++ "return " ++ name
    | none => ""
  return "[" ++ String.intercalate "," marks ++ result ++ "]"

/-- Both a subprogram and its locals use the declaration's signature.
SIMPLE_NAME itself does not include that signature. -/
private def regionName (lib : Library) (id : DeclId) : String := Id.run do
  let decl := lib.names.declarations[id.index]!
  let name := decl.name.simpleName
  unless [.function_, .procedure].contains decl.kind do return name
  let some site := lib.index.declarations.find? (·.declaration == decl.completionOf.getD id)
    | return name
  return name ++ signature site.tree

/-- Stop at the declaration's owning region. A process reading a signal
declared in an enclosing architecture contributes no process segment. -/
private def path (d : Design) (owner : InstanceId) (target : DeclId) (full : Bool) : List String := Id.run do
  let lib := d.program.behavior.library
  let decl := lib.names.declarations[target.index]!
  let mut current := some owner
  let mut parts := []
  let mut found := false
  let mut localScope := decl.scope
  for _ in [:lib.names.scopes.size] do
    let region := lib.names.scopes[localScope.index]!
    unless [.subprogram, .loop_, .packageBody].contains region.kind do break
    let parent := region.parent.getD localScope
    if let some item := lib.names.scopes[parent.index]!.declarations.find? (fun id =>
        lib.names.declarations[id.index]!.memberScope == some localScope) then
      parts := regionName lib item :: parts
    localScope := parent
  for _ in [:d.instances.size] do
    let some id := current | break
    let inst := d.instances[id.index]!
    if inst.scopes.contains localScope || decl.memberScope.any inst.scopes.contains then found := true
    if !found then
      if let some pkg := inst.packages.lookup localScope then
        parts := (pkg.drop (inst.path.length + 1)).toString.toLower.splitOn "." ++ parts
        found := true
    if found then
      if let some part := segment d inst full then parts := part :: parts
    current := inst.parent
  return parts

/-- Format the colon-separated VHDL path, including the final colon for
a region and preserving case inside extended identifiers. -/
def render (d : Design) (owner : InstanceId) (target : DeclId) (full : Bool) : Value := Id.run do
  let lib := d.program.behavior.library
  let decl := lib.names.declarations[target.index]!
  if d.limits.redactPaths then return .array [.enumeration ':'.toNat]
  let mut parts := path d owner target full
  for unit in lib.index.units do
    if unit.scope == decl.scope || unit.declaration == target then
      if [.package_, .packageInstance].contains unit.kind then
        parts := [lib.names.declarations[unit.library.index]!.name.simpleName,
          lib.names.declarations[unit.declaration.index]!.name.simpleName] ++ parts
      break
  let region := [.entity, .architecture, .package_].contains decl.kind
  if !region then parts := parts ++ [regionName lib target]
  let suffix := if region || [.function_, .procedure, .label].contains decl.kind then ":" else ""
  let text := ":" ++ String.intercalate ":" parts ++ suffix
  return .array (text.toList.map fun c => .enumeration c.toNat)

end LeanVHDL.ResolvedCore.Semantic.Concurrent.NameAttributes
