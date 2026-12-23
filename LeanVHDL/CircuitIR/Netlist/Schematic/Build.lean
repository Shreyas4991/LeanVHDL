/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Schematic.Equations

/-!
# Constructing a schematic from a checked machine

Both views share the exporter's partition, storage inference and structural
constraints. The builder routes each view separately because pruning can
remove private inter-module links. Changes are indexed by the original
target wire, even when a gate changes its primitive or its inputs.
-/

namespace LeanVHDL.CircuitIR.Netlist.Schematic

open Hierarchy ResolvedCore

/-- Identify changed driver equations and storage inputs before introducing
any diagram-specific intermediate wires. -/
private def differences (before after : List (Part n)) : Std.HashMap Nat Change := Id.run do
  let mut gates : Std.HashMap Nat (Formula n) := {}
  let mut enables : Std.HashMap Nat (Formula n) := {}
  for part in after do
    for g in part.gates do gates := gates.insert g.target.val g.expression
    for c in part.cells do
      gates := gates.insert c.gate.target.val c.gate.expression
      enables := enables.insert c.gate.target.val c.enable
  let mut result := {}
  for part in before do
    for g in part.gates do
      match gates[g.target.val]? with
      | none => result := result.insert g.target.val Change.removed
      | some x => if x != g.expression then result := result.insert g.target.val Change.rewritten
    for c in part.cells do
      let i := c.gate.target.val
      if gates[i]? != some c.gate.expression || enables[i]? != some c.enable then
        result := result.insert i Change.rewritten
    for (i,_) in part.seeds do
      if !after.any (fun p => p.seeds.any (·.1 == i)) then result := result.insert i.val Change.removed
  return result

/-- A child node connects its parent's nets by the original port order. -/
private def instanceNode (child : Part n) : Node := Id.run do
  let mut inputs := #[]
  let mut outputs := #[]
  for port in child.ports do
    for (i,name) in port.bits do
      let pin : Pin := ⟨i.val,name,none⟩
      if port.input then inputs := inputs.push pin else outputs := outputs.push pin
  return {symbol := .instance, path := child.info.path, title := child.label,
          child := some child.id.index, kept := child.dontTouch, origin := child.info.origin,
          detail := child.info.entity, inputs, outputs}

/-- Choose the declaration belonging to this formal instead of an alias in
the parent. Private links use the declaration of their underlying signal. -/
private def addPorts (p : Program) (part : Part p.nets.size) (keep : Std.HashSet Nat) :
    StateM Builder Unit := do
  for port in part.ports do
    let keys := port.formals.toArray
    for (i,name) in port.bits, j in [:port.pins.length] do
      let pin : Pin := ⟨i.val,name,keys[j]?⟩
      let net := p.nets[i]
      let view := net.views.find? fun v =>
        pin.formal.any fun (obj,_) => v.info.source.any (·.index == obj)
      let info := (view.getD net.source).info
      addNode {
        symbol := if port.input then .input else .output
        title := name, path := info.path, origin := info.origin
        detail := info.name, kept := keep.contains i.val
        inputs := if port.input then #[] else #[pin]
        outputs := if port.input then #[pin] else #[] }

/-- Match RAM inference to the backend and emit each state bit only once. -/
private def addStorage (d : Semantic.Concurrent.Design) (part : Part n) (keep : Std.HashSet Nat)
    (changes : Std.HashMap Nat Change) : StateM Builder Unit := do
  let mut grouped : Std.HashSet Nat := {}
  for mem in inferMemories d part.cells do
    addMemory mem keep changes
    for c in mem.rows.flatten do grouped := grouped.insert c.gate.target.val
  for c in part.cells do
    let i := c.gate.target.val
    unless grouped.contains i do addCell c keep (changes.getD i .same)

/-- Emit one instance's terminals, children, combinational logic and storage. -/
private def buildNodes (p : Program) (part : Part p.nets.size) (children : Array Node)
    (keep : Std.HashSet Nat) (changes : Std.HashMap Nat Change) : StateM Builder Unit := do
  addPorts p part keep
  for node in children do addNode node
  for (i,b) in part.seeds do
    let info := p.nets[i].source.info
    addNode {
      symbol := .literal, title := if b then "1" else "0"
      path := info.path, origin := info.origin, kept := keep.contains i.val
      change := changes.getD i.val .same, outputs := #[⟨i.val,info.name,none⟩] }
  for g in part.gates do addGate g keep (changes.getD g.target.val .same)
  addStorage p.source.design part keep changes

/-- Show the parent's spelling of each actual on a child port. A local
vector port uses its declared index, including ascending and nonzero bounds. -/
private def signalNames (p : Program) (part : Part p.nets.size) (nodes : Array Node) :
    Std.HashMap Nat String := Id.run do
  let mut names : Std.HashMap Nat String := {}
  for port in part.ports do
    for (i,name) in port.bits do
      let info := p.nets[i].source.info
      names := names.insertIfNew i.val s!"{part.info.path}.{name} · {info.typeName}"
  for node in nodes do
    for pin in node.outputs do
      if names.contains pin.wire then continue
      let some net := p.nets[pin.wire]? | continue
      let localView := net.views.find? fun v =>
        p.source.design.objects[v.leaf.object.index]?.any (·.owner == part.id)
      let info := (localView.getD net.source).info
      names := names.insert pin.wire s!"{info.path} · {info.typeName}"
  return names

/-- Child-first order supplies a complete interface for each parent. -/
private def sheets (p : Program) (parts : List (Part p.nets.size)) (keep : Std.HashSet Nat)
    (changes : Std.HashMap Nat Change) : Except String (Array Sheet) := do
  let mut children : Std.HashMap Nat (Array Node) := {}
  let mut result := #[]
  for part in route parts do
    let id := part.id.index
    let build := buildNodes p part (children.getD id #[]) keep changes
    let nodes := (build.run {next := p.nets.size}).2.nodes
    let wires ← connect nodes
    let parent := part.parent.map (·.index)
    result := result.push {
      id, parent, nodes, wires, entity := part.info.entity, names := signalNames p part nodes
      path := part.info.path, kept := part.dontTouch }
    if let some k := parent then
      children := children.insert k ((children.getD k #[]).push (instanceNode part))
  return result

/-- Compile once and retain both versions for interactive comparison.
Automatic delay-line protection is shown on both sides of the comparison. -/
def build (files : List SourceFile) (top : Semantic.Concurrent.Top) (genericMap : Option String)
    (hierarchical : Bool) (encoding : StateEncoding) (flatten dontTouch : List String) :
    Except String Diagram := do
  let m ← Machine.compile files top genericMap encoding
  let p := m.logic.program
  let (keep,before) ← (Verilog.plan m hierarchical true flatten dontTouch).mapError
    (SourceFile.formatDiagnostics files top.entity)
  let (after,stats) := Optimization.run m keep.pins before
  let changes := differences before after
  return {
    root := p.source.design.root.index, stats
    original := ← sheets p before keep.pins changes
    optimized := ← sheets p after keep.pins changes }

/-- Text alternative for terminals and batch builds. -/
def Diagram.toText (diagram : Diagram) (optimized : Bool) : String := Id.run do
  let sheets := if optimized then diagram.optimized else diagram.original
  let count := if optimized then diagram.stats.retained else diagram.stats.original
  let mut lines := #[s!"{count} equations · {diagram.stats.storage} storage bits"]
  for sheet in sheets.reverse do
    let mark := if sheet.kept then " [keep]" else ""
    lines := lines.push s!"{sheet.path} ({sheet.entity}){mark}"
    for node in sheet.nodes do
      let pins := fun (xs : Array Pin) => String.intercalate "," (xs.toList.map (toString ·.wire))
      let keep := if node.kept then " [keep]" else ""
      lines := lines.push s!"  {node.title} {node.path} ({pins node.inputs}) → {pins node.outputs}{keep}"
  return String.intercalate "\n" lines.toList

end LeanVHDL.CircuitIR.Netlist.Schematic
