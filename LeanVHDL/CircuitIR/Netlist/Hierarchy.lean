/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Storage
import LeanVHDL.CircuitIR.Netlist.Interface

/-!
# Entity boundaries in an elaborated machine

Hierarchical export assigns each gate, storage cell and input expression to
its nearest retained entity. Selective flattening removes an instance
boundary and promotes its surviving children. The underlying net catalogue
and the extracted equations are shared with flat export.
-/

namespace LeanVHDL.CircuitIR.Netlist.Hierarchy

open ResolvedCore

/-- A module in the entity tree. Processes, blocks and generate scopes
belong to their enclosing entity. -/
structure Part (n : Nat) where
  /-- Index of this entity in the source instance table. -/
  id : InstanceId
  /-- Closest enclosing design entity retained by the caller. -/
  parent : Option InstanceId
  /-- Entity, architecture and elaborated generic values. -/
  info : ComponentInfo
  /-- Instance label, including the original label of a bound component. -/
  label : String
  /-- Public ports in VHDL declaration order. -/
  ports : List (Verilog.Port n)
  /-- A retained module with an explicit preservation constraint. -/
  dontTouch : Bool := false
  /-- Constant input associations evaluated in this scope. -/
  seeds : List (Fin n × Bool)
  /-- Combinational gates owned directly by this entity. -/
  gates : List (Gate n)
  /-- Registers and latches owned directly by this entity. -/
  cells : List (Cell n)

/-- Component binding inserts an internal entity node. Users select the
component by its source label, including within a generated instance. -/
private def publicPath (path : String) : String :=
  path.replace ".$entity" ""

/-- Basic VHDL identifiers are case insensitive. Treat paths containing
extended identifiers literally to preserve their case. -/
private def pathKey (path : String) : String :=
  if path.contains '\\' then path else path.toLower

/-- Resolve all selections before changing any boundaries. A misspelling
or a duplicate selection is diagnosed at the export call. -/
def selections (d : Semantic.Concurrent.Design) (paths : List String) (protect := false) :
    Result (Std.HashSet Nat) := do
  let root := d.instances[d.root.index]!.path
  let mut selected : Std.HashSet Nat := {}
  for name in paths do
    let mut matches_ := []
    for node in d.instances, i in [:d.instances.size] do
      unless node.kind matches .entity .. do continue
      let path := publicPath node.path
      if pathKey path == pathKey name || pathKey path == pathKey (root ++ "." ++ name) then
        matches_ := i :: matches_
    let [i] := matches_ | Lowering.fail s!"unknown or ambiguous entity path '{name}'"
    if i == d.root.index && !protect then Lowering.fail "cannot flatten the top entity"
    if selected.contains i then Lowering.fail s!"duplicate instance selection '{name}'"
    selected := selected.insert i
  return selected

/-- Instances are elaborated parent first. Record the nearest retained
owner for every process, block, generate iteration and entity in one pass. -/
private def owners (d : Semantic.Concurrent.Design) (selected : Std.HashSet Nat) :
    Array InstanceId := Id.run do
  let mut table := #[]
  for node in d.instances, i in [:d.instances.size] do
    let parent := node.parent.map (fun p => table[p.index]!) |>.getD d.root
    let keep := (node.kind matches .entity ..) && !selected.contains i
    table := table.push (if keep then ⟨i⟩ else parent)
  return table

/-- An implicit input assignment belongs to the caller. Its target is a
formal port in the child, while its operands refer to the caller's signals. -/
private def scope (gate : Gate n) : InstanceId :=
  match gate.original.code with
  | .association _ _ actual => actual.owner
  | _ => gate.original.owner

/-- Group objects once by owner, preserving their relative source order. -/
private def buckets (table : Array InstanceId) (owner : α → InstanceId) (items : List α) :
    Std.HashMap Nat (List α) :=
  items.foldr (fun item acc =>
    let i := table[(owner item).index]!.index
    acc.insert i (item :: acc.getD i [])) {}

/-- Use the component's label when its bound entity has no statement of its own. -/
private def label (source : Source.Snapshot) : Result String := do
  let d := source.resolved.design
  let node := d.instances[source.owner.index]!
  if let some parent := node.parent then
    if let .component .. := d.instances[parent.index]!.kind then
      return (← Source.capture source.resolved parent).info.label
  return source.info.label

/-- Parent readiness can change the global schedule between otherwise
identical children. Restore local source order before comparing modules.
All local wires are declared before any assignments are emitted. -/
private def sourceOrder (g : Gate n) : List Nat :=
  g.process.index :: (g.output.source.map (·.index)).getD 0 :: g.output.selection

/-- Visit children before parents so the emitter can refer to an already
specialized module at every retained instance. -/
def parts (m : Machine) (flatten : List String := []) (preserve : Std.HashSet Nat := {})
    (implicitOnly := false) :
    Result (List (Part m.logic.program.nets.size)) := do
  let p := m.logic.program
  let d := p.source.design
  let mut selected ← selections d flatten
  for i in selected do
    if preserve.contains i then
      Lowering.fail s!"cannot flatten protected instance '{publicPath d.instances[i]!.path}'"
  if implicitOnly then
    for i in [:d.instances.size] do
      if i != d.root.index && !preserve.contains i then selected := selected.insert i
  let table := owners d selected
  let index := Verilog.laneIndex p
  let gates := buckets table scope p.gates
  let cells := buckets table (fun c => scope c.gate) m.cells
  let seeds := buckets table (fun (pin,_) =>
    let obj := d.objects[p.nets[pin].source.leaf.object.index]!
    (obj.actual.map (·.owner)).getD obj.owner) p.seeds
  let mut result := []
  for node in d.instances, i in [:d.instances.size] do
    unless table[i]!.index == i do continue
    let source ← Source.capture p.source ⟨i⟩
    let part : Part p.nets.size := {
      id := ⟨i⟩, parent := node.parent.map (fun parent => table[parent.index]!)
      info := source.info, label := ← label source, ports := ← Verilog.interfacePorts index source
      dontTouch := preserve.contains i, seeds := seeds.getD i [], cells := cells.getD i []
      gates := (gates.getD i []).mergeSort (fun a b => sourceOrder a ≤ sourceOrder b) }
    result := part :: result
  return result

end LeanVHDL.CircuitIR.Netlist.Hierarchy
