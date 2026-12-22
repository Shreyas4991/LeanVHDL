/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL.CircuitIR.Netlist.Storage

/-!
# Entity boundaries in an elaborated machine

Each elaborated entity can become a separate module. A boundary carries
only nets read across that boundary. The original alias classes determine
the connections, so repeated instances and specialized generics do not
depend on the spelling of an internal signal.
-/

namespace LeanVHDL.CircuitIR.Netlist.Hierarchy

open ResolvedCore

/-- A module in the entity tree. Processes, blocks and generate scopes
belong to their enclosing entity. -/
structure Part (n : Nat) where
  /-- Index of this entity in the source instance table. -/
  id : InstanceId
  /-- Closest enclosing design entity. -/
  parent : Option InstanceId
  /-- Entity name before Verilog escaping and specialization. -/
  entity : String
  /-- Input nets required anywhere in this subtree. -/
  inputs : List (Fin n)
  /-- Internally driven nets required outside the subtree. -/
  outputs : List (Fin n)
  /-- Combinational gates owned directly by this entity. -/
  gates : List (Gate n)
  /-- Registers and latches owned directly by this entity. -/
  cells : List (Cell n)

/-- List enclosing entity instances, starting with the closest one. -/
private def ancestors (d : Semantic.Concurrent.Design) (id : InstanceId) :
    List InstanceId := Id.run do
  let mut result := []
  let mut current := some id
  for _ in [:d.instances.size] do
    let some i := current | break
    let node := d.instances[i.index]!
    if let .entity .. := node.kind then result := i :: result
    current := node.parent
  return result.reverse

/-- Include trigger signals as well as data inputs in an entity's interface. -/
private def dependencies (cell : Cell n) : List (Fin n) :=
  let data := cell.gate.expression.dependencies ++ cell.enable.dependencies
  match cell.trigger with
  | .latch => data
  | .edge clk rst => clk.pin :: (rst.toList.map (·.1.pin) ++ data)

/-- Identify the original entity supplying each checked equation. -/
private def owner (gate : Gate n) : Option InstanceId :=
  gate.info.source.map Prod.fst

/-- Classify a net by the location of its unique driver and all of its uses.
A top-level output also counts as an external use. -/
private def partition (m : Machine) (paths : Array (List InstanceId)) (id : InstanceId) :
    Result (Part m.logic.program.nets.size) := do
  let p := m.logic.program
  let inside := fun (g : Gate p.nets.size) => (owner g).any fun i => paths[i.index]!.contains id
  let (gates, other) := p.gates.partition inside
  let (cells, external) := m.cells.partition (fun cell => inside cell.gate)
  let driven := gates.map (·.target) ++ cells.map (·.gate.target)
  let used := (gates.flatMap (·.expression.dependencies) ++ cells.flatMap dependencies).eraseDups
  let outside := other.flatMap (·.expression.dependencies) ++ external.flatMap dependencies ++
    p.outputs.toList.map (·.net)
  let info := (← Source.capture p.source id).info
  return {
    id, parent := paths[id.index]![1]?, entity := info.entity
    inputs := used.filter (!driven.contains ·)
    outputs := driven.filter outside.contains
    gates := gates.filter (fun g => owner g == some id)
    cells := cells.filter (fun c => owner c.gate == some id) }

/-- Partition the existing circuit without re-elaborating any source unit.
The exporter supplies global constant seeds at the root. -/
def parts (m : Machine) : Result (List (Part m.logic.program.nets.size)) := do
  let d := m.logic.program.source.design
  let paths := (Array.range d.instances.size).map (fun i => ancestors d ⟨i⟩)
  let mut result := []
  for node in d.instances, i in [:d.instances.size] do
    if let .entity .. := node.kind then
      result := (← partition m paths ⟨i⟩) :: result
  unless (result.map (·.gates.length)).sum == m.logic.program.gates.length &&
      (result.map (·.cells.length)).sum == m.cells.length do
    Lowering.fail "missing entity ownership in hierarchical export"
  return result

end LeanVHDL.CircuitIR.Netlist.Hierarchy
