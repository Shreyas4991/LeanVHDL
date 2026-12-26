/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Hierarchy

/-!
# Structural constraints for timing-sensitive circuits

Preservation uses resolved VHDL declarations and elaborated instance paths.
An entity, architecture or instance label protects its entire subtree. A
signal protects its driver and the combinational logic feeding it. Adjacent
buffer and inverter assignments also retain their individual stages during
optimization. These rules describe structure in the exported RTL.
-/

namespace LeanVHDL.CircuitIR.Netlist

open ResolvedCore

/-- Constraints indexed by original instance numbers and checked net numbers. -/
structure Preservation where
  /-- Scopes excluded from flattening, including nested design entities. -/
  scopes : Std.HashSet Nat := {}
  /-- Nets whose individual driving equations must survive unchanged. -/
  pins : Std.HashSet Nat := {}

namespace Preservation

/-- Accept Boolean attributes and common string encodings. Fail on any
unrecognized value so a misspelled constraint cannot silently turn off. -/
private def enabled (d : Semantic.Concurrent.Design) (owner : InstanceId)
    (value : Semantic.Expr) : Result Bool := do
  if value.staticness == .dynamic then
    Lowering.fail "preservation attributes must be static" value.origin
  let v ← Semantic.Concurrent.evaluate d owner value
  if value.type == Semantic.Builtin.boolean then
    if let .enumeration b := v then return b == 1
  if value.type == Semantic.Builtin.string then
    if let .array chars := v then
      let text := String.ofList (chars.filterMap fun c => match c with
        | .enumeration n => some (Char.ofNat n)
        | _ => none)
      match text.toLower with
      | "true" | "yes" | "on" | "1" => return true
      | "false" | "no" | "off" | "0" => return false
      | _ => pure ()
  Lowering.fail "expected a Boolean or recognized string preservation value" value.origin

/-- A target can have several independent requests. Any active request wins. -/
private abbrev Constraints := Std.HashMap Nat (List Semantic.Expr)

/-- Use semantic attribute coverage, including aliases, ALL and OTHERS. -/
private def constraints (lib : Semantic.Library) : Constraints := Id.run do
  let mut result : Constraints := {}
  for a in lib.attributes do
    let key := lib.names.declarations[a.attributeId.index]!.name.key
    unless ["id:keep", "id:dont_touch", "id:preserve", "id:keep_hierarchy"].contains key do continue
    let i := a.target.index
    result := result.insert i (a.value :: result.getD i [])
  return result

/-- Resolve a statement label without relying on the instance path spelling. -/
private def label? (d : Semantic.Concurrent.Design) (node : Semantic.Concurrent.Instance) :
    Option DeclId := do
  let ref ← node.source
  let region ← d.program.regions.find? (·.scope == ref.scope)
  (← region.statements[ref.position]?).label

/-- Check the defining declarations in their own scopes and the label
in the parent where its specification was written. -/
private def marked (d : Semantic.Concurrent.Design) (attrs : Constraints)
    (i : InstanceId) (node : Semantic.Concurrent.Instance) : Result Bool := do
  if attrs.isEmpty then return false
  if let some label := label? d node then
    if ← (attrs.getD label.index []).anyM (enabled d (node.parent.getD i)) then return true
  let decls := match node.kind with
    | .entity e a => [e,a]
    | .component c => [c]
    | _ => []
  for decl in decls do
    if ← (attrs.getD decl.index []).anyM (enabled d i) then return true
  return false

/-- Resolve source and command constraints before flattening changes parents. -/
private def scopesFor (d : Semantic.Concurrent.Design) (attrs : Constraints)
    (paths : List String) : Result (Std.HashSet Nat) := do
  let mut result ← Hierarchy.selections d (paths.filter (· != "*")) true
  if paths.contains "*" then result := result.insert d.root.index
  for node in d.instances, i in [:d.instances.size] do
    if node.parent.any (fun p => result.contains p.index) || (← marked d attrs ⟨i⟩ node) then
      result := result.insert i
  return result

/-- Resolve signal directives once per object, then cover every lane and alias. -/
private def markedObjects (d : Semantic.Concurrent.Design) (attrs : Constraints) : Result (Std.HashSet Nat) := do
  let mut objects : Std.HashSet Nat := {}
  for obj in d.objects, i in [:d.objects.size] do
    if ← (attrs.getD obj.declaration.index []).anyM (enabled d obj.owner) then
      objects := objects.insert i
  return objects

/-- Project preserved object IDs onto all binary aliases. -/
private def signalPins (p : Program) (objects : Std.HashSet Nat) : Std.HashSet Nat := Id.run do
  let mut pins : Std.HashSet Nat := {}
  if objects.isEmpty then return pins
  for net in p.nets, i in [:p.nets.size] do
    if net.views.any (fun v => objects.contains v.leaf.object.index) then pins := pins.insert i
  return pins

/-- A labeled concurrent assignment has no instance of its own. Evaluate
its attributes once per elaborated statement, including generated copies. -/
private def markedStatements (d : Semantic.Concurrent.Design) (attrs : Constraints) :
    Result (Std.HashSet Nat) := do
  let mut result : Std.HashSet Nat := {}
  if attrs.isEmpty then return result
  for process in d.processes, i in [:d.processes.size] do
    let some label := process.statementLabel | continue
    if ← (attrs.getD label.index []).anyM (enabled d process.owner) then
      result := result.insert i
  return result

/-- Resolve preservation requests in the original instance and declaration spaces. -/
def directives (d : Semantic.Concurrent.Design) (paths : List String) :
    Result (Std.HashSet Nat × Std.HashSet Nat × Std.HashSet Nat) := do
  let attrs := constraints d.program.behavior.library
  return (← scopesFor d attrs paths, ← markedObjects d attrs, ← markedStatements d attrs)

/-- Recognize a single explicitly wired buffer or inverter. -/
private def stage? (g : Gate n) : Option Nat :=
  match g.expression with
  | .not (.read pin _) => some pin.val
  | .read pin _ => do
    -- A concatenation or arithmetic result can contain individual wire
    -- lanes without describing a separate buffer stage in the source.
    let [assignment] := g.assignments | none
    match (← assignment.transaction.value).term with
    | .reference .. | .index .. | .slice .. | .field .. => some pin.val
    | _ => none
  | _ => none

/-- Preserve adjacent stages even if an otherwise unused tap is their only
consumer. Preserve upstream combinational drivers in reverse schedule order. -/
private def protectDrivers (gates : List (Gate n)) (initial : Std.HashSet Nat)
    (scopes : Std.HashSet Nat) (optimize : Bool) : Std.HashSet Nat := Id.run do
  let mut pins := initial
  let mut stages : Std.HashSet Nat := {}
  for g in gates do
    if scopes.contains g.original.owner.index then pins := pins.insert g.target.val
    if optimize then
      if let some pin := stage? g then
        if stages.contains pin then pins := pins.insert g.target.val
        stages := stages.insert g.target.val
  for g in gates.reverse do
    if pins.contains g.target.val then
      for input in g.expression.dependencies do pins := pins.insert input.val
  return pins

/-- Protect storage, including combinational paths into its data and enables.
Ordinary registers remain distinct even without explicit constraints. -/
def resolve (m : Machine) (paths : List String) (optimize : Bool) : Result Preservation := do
  let p := m.logic.program
  let d := p.source.design
  let (scopes,objects,marked) ← directives d paths
  let mut pins := signalPins p objects
  unless marked.isEmpty do
    for g in p.gates do
      if marked.contains g.process.index then pins := pins.insert g.target.val
  for cell in m.cells do
    if scopes.contains cell.gate.original.owner.index || marked.contains cell.gate.process.index ||
        pins.contains cell.gate.target.val then
      pins := pins.insert cell.gate.target.val
      for pin in cell.gate.expression.dependencies ++ cell.enable.dependencies do
        pins := pins.insert pin.val
  return ⟨scopes, protectDrivers p.gates pins scopes optimize⟩

end Preservation
end LeanVHDL.CircuitIR.Netlist
