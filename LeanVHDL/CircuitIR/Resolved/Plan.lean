/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Extract
import LeanVHDL.CircuitIR.Resolved.Optimize
import LeanVHDL.CircuitIR.Netlist.Specialize

/-!
# Module boundaries for resolved circuits

Each module owns the equation for every local driving value. The caller
owns the input and readback equations supplying its children. Separate
outgoing drives and returning samples let the existing hierarchy linker
route a shared bus without feeding a child's readback into its own drive.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore Netlist

/-- Each target appears once, with every contribution in its original order. -/
abbrev Module (n : Nat) := Hierarchy.Block n (List (Fin n × Equation n))

/-- Shared input to the Verilog exporter and both schematic views. -/
structure Plan (n : Nat) where
  /-- Child-first modules, before the linker adds private crossing ports. -/
  modules : List (Module n)
  /-- Original signal indices protected from rewriting. -/
  keep : Std.HashSet Nat

/-- All data and control wires required by the implementation. -/
def Driver.operands (d : Driver n) : List (Fin n) :=
  d.data.reads ++ d.register.toList.map (·.clock)

/-- A rewrite is local to the driver. Its identity and edge rule survive. -/
def Driver.expression (d : Driver n) (optimize protected_ : Bool) : Term n :=
  if optimize && !protected_ then d.data.simplify else d.data

namespace Plan

/-- Map the shared declaration and label constraints onto all drives.
Protect upstream dependencies, including storage inputs. -/
private def constraints (m : Machine) (paths : List String) (optimize : Bool) :
    Result Preservation := do
  let d := m.source.resolved.design
  let (scopes,objects,marked) ← Preservation.directives d paths
  let mut pins : Std.HashSet Nat := {}
  let mut stages : Std.HashSet Nat := {}
  for i in m.schedule.order do
    let obj := m.signals[i].leaf.object.index
    if objects.contains obj || scopes.contains d.objects[obj]!.owner.index then pins := pins.insert i.val
    for drive in (m.graph i).drivers do
      if let .process k := drive.id then
        if marked.contains k then pins := pins.insert i.val
      if optimize && drive.register.isNone && (drive.id matches .process _) then
        match drive.data with
        | .read j | .inv (.read j) =>
          if stages.contains j.val then pins := pins.insert i.val
          stages := stages.insert i.val
        | _ => pure ()
  let mut pending := pins.toList
  for _ in [:m.signals.size] do
    let i :: rest := pending | break
    pending := rest
    if h : i < m.signals.size then
      for j in (m.graph ⟨i,h⟩).drivers.flatMap Driver.operands do
        unless pins.contains j.val do
          pins := pins.insert j.val
          pending := j.val :: pending
  return ⟨scopes,pins⟩

/-- Only the original signal participates in port grouping. Readback lanes
inherit their ordering from the corresponding drive lanes. -/
private def lanes (m : Machine) : Verilog.LaneIndex m.signals.size := Id.run do
  let mut index := {}
  for i in List.finRange m.signals.size do
    let s := m.signals[i]
    unless s.readback do index := index.insert (s.leaf.object.index,s.leaf.path) [i]
  return index

/-- The external interface keeps a single INOUT. Inside the hierarchy each
direction is explicit, even when a converter changes the returned value. -/
private def ports (m : Machine) (index : Verilog.LaneIndex m.signals.size) (flat : Bool)
    (source : Source.Snapshot) : Result (List (Verilog.Port m.signals.size)) := do
  let root := source.owner == m.source.owner
  if root && flat then
    return (List.finRange m.signals.size).filterMap fun i =>
      let s := m.signals[i]
      if !s.boundary then none else
        some {name := Verilog.portName s.info, input := s.info.mode == .in_, bounds := none
              pins := [i], bidirectional := s.info.mode == .inout}
  let groups ← Verilog.interfacePorts index source
  return groups.flatMap fun p =>
    if !p.pins.any (fun i => m.signals[i].info.mode == .inout) then [p]
    else if root then [{p with bidirectional := true}]
    else [{p with name := p.name ++ "__drive"},
          {p with name := p.name ++ "__read", input := true, pins := p.pins.map m.effective}]

/-- An association supplying a child input belongs to the enclosing scope.
Local signals, including internal buses, remain with their declaration. -/
private def owner (d : Semantic.Concurrent.Design) (s : Signal) : InstanceId :=
  let obj := d.objects[s.leaf.object.index]!
  let decl := d.program.behavior.library.names.declarations[obj.declaration.index]!
  if s.readback || (decl.kind == .port && s.info.mode == .in_) then
    d.instances[obj.owner.index]!.parent.getD obj.owner
  else obj.owner

/-- Partition before simplifying, so optimization cannot remove a boundary. -/
def build (m : Machine) (hierarchical optimize : Bool) (flatten paths : List String) :
    Result (Plan m.signals.size) := do
  let d := m.source.resolved.design
  let keep ← constraints m paths optimize
  let flat := !hierarchical && flatten.isEmpty
  let table ← Hierarchy.ownerTable d flatten keep.scopes flat
  let boundaries ← Hierarchy.boundaries m.source.resolved table keep.scopes (ports m (lanes m) flat)
  let mut buckets : Std.HashMap Nat (List (Fin m.signals.size)) := {}
  for i in (List.finRange m.signals.size).reverse do
    if let .input := m.graph i then continue
    let id := table[(owner d m.signals[i]).index]!.index
    buckets := buckets.insert id (i :: buckets.getD id [])
  let modules := boundaries.map fun boundary =>
    let targets := buckets.getD boundary.id.index []
    let operands := targets.flatMap fun i => (m.graph i).drivers.flatMap Driver.operands
    {toBoundary := boundary, targets, operands, logic := targets.map fun i => (i,m.graph i) : Module _}
  return ⟨modules, keep.pins⟩

/-- Count source contributions independently of their resolution points. -/
def stats (plan : Plan n) : OptimizationStats := Id.run do
  let mut result : OptimizationStats := {
    original := 0, retained := 0, protectedGates := 0, folded := 0, storage := 0 }
  for part in plan.modules do
    for (i,e) in part.logic do
      let kept := plan.keep.contains i.val
      for d in e.drivers do
        if d.register.isSome then result := {result with storage := result.storage + 1}
        else
          result := {result with original := result.original + 1, retained := result.retained + 1}
          if kept then result := {result with protectedGates := result.protectedGates + 1}
          if let .literal _ := d.expression true kept then
            unless d.data matches .literal _ do result := {result with folded := result.folded + 1}
  return result

end Plan
end LeanVHDL.CircuitIR.Resolved
