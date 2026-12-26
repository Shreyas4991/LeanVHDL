/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Schematic.Model

/-!
# Schematic symbols for combinational and sequential equations

Nested expressions become connected gates. The final gate drives the
original checked wire, while intermediate results receive sheet-local
numbers. Storage outputs retain their original identities so feedback
and control signals can be connected after all symbols have been built.
-/

namespace LeanVHDL.CircuitIR.Netlist.Schematic

/-- Nodes under construction and the next free intermediate number. -/
structure Builder where
  /-- All symbols emitted on this sheet. -/
  nodes : Array Node := #[]
  /-- Starts at the size of the checked net catalogue. -/
  next : Nat

/-- Add one symbol without disturbing any previously allocated pins. -/
def addNode (node : Node) : StateM Builder Unit :=
  modify fun s => {s with nodes := s.nodes.push node}

/-- Name the binary primitive as it appears on the schematic. -/
def binaryName : Binary → String
  | .and => "AND"
  | .or => "OR"
  | .xor => "XOR"
  | .nand => "NAND"
  | .nor => "NOR"
  | .xnor => "XNOR"
  | .eq => "EQ"
  | .ne => "NE"

/-- Preserve static positions even though they have no operand wire. -/
private def pattern (bits : List (Option Bool)) : String :=
  String.ofList (bits.map fun b => match b with
    | none => '·'
    | some true => '1'
    | some false => '0')

/-- Identify the selected bit of a word operator or constant ROM. -/
private def wordNode (base : Node) (spec : WordSpec) (i : Nat) (args : Array Pin) : Node :=
  let (symbol,title) := match spec.op with
    | .lookup rows => (Symbol.rom,s!"ROM {rows.length}")
    | .product => (.arithmetic,"MUL")
    | .quotient => (.arithmetic,"DIV")
    | .remainder => (.arithmetic,"REM")
    | .modulus => (.arithmetic,"MOD")
  let sign := if spec.signed then "signed" else "unsigned"
  let detail := s!"{sign} · bit {i} of {spec.width} · {pattern spec.left} {pattern spec.right}"
  {base with symbol, title, detail, inputs := args}

/-- Assign a local wire to an operand or reuse the checked output number. -/
def destination (node : Node) : StateM Builder Pin := do
  if let some pin := node.outputs[0]? then return pin
  let i := (← get).next
  modify fun s => {s with next := i + 1}
  return ⟨i,s!"t{i}",none⟩

/-- A direct reference inside a formula consumes its source without a
buffer. A standalone assignment still has its own output symbol. -/
private def emit (base : Node) (role : String) : Formula n → StateM Builder Pin
  | .read i info => do
    let src := {wire := i.val, label := role, formal := info.source.map (·.index,info.selection) : Pin}
    let some out := base.outputs[0]? | return src
    addNode {base with symbol := .buffer, title := "BUF", inputs := #[src]}
    return out
  | x => do
    let out ← destination base
    let child := {base with outputs := #[]}
    let node := {base with outputs := #[out]}
    match x with
    | .read .. => pure ()
    | .constant b =>
      addNode {node with symbol := .literal, title := if b then "1" else "0"}
    | .not a =>
      addNode {node with symbol := .inverter, title := "NOT", inputs := #[← emit child "A" a]}
    | .binary op a b =>
      addNode {node with
        symbol := .binary op, title := binaryName op,
        inputs := #[← emit child "A" a, ← emit child "B" b]}
    | .choose c a b =>
      addNode {node with
        symbol := .mux, title := "MUX",
        inputs := #[← emit child "1" a, ← emit child "0" b, ← emit child "S" c]}
    | .word spec i m args =>
      let pins ← (List.finRange m).mapM fun j => emit child s!"in{j.val}" (args j)
      addNode (wordNode node spec i pins.toArray)
    return {out with label := role}

/-- Associate nested operations with their enclosing VHDL assignment. -/
private def metadata (g : Gate n) (keep : Std.HashSet Nat) (change : Change) : Node :=
  let site := g.assignments.head?.map (·.target.origin)
  {symbol := .buffer, title := "", path := g.output.path, kept := keep.contains g.target.val,
   change, origin := site.getD g.output.origin}

/-- Emit one combinational driver, including an explicit buffer for a copy. -/
def addGate (g : Gate n) (keep : Std.HashSet Nat) (change : Change) : StateM Builder Unit := do
  let base := metadata g keep change
  discard (emit {base with outputs := #[⟨g.target.val,g.output.name,none⟩]} "A" g.expression)

/-- Include clock polarity and both the level and value of asynchronous reset. -/
private def controls (trigger : Trigger n) : Array Pin :=
  match trigger with
  | .latch => #[]
  | .edge clk rst =>
    let clock : Pin := ⟨clk.pin.val, if clk.high then "CLK↑" else "CLK↓", none⟩
    match rst with
    | none => #[clock]
    | some (r,b) =>
      let name := (if r.high then "RST" else "/RST") ++ (if b then "=1" else "=0")
      #[clock,⟨r.pin.val,name,none⟩]

/-- Every stored bit can have independent data and enable equations. -/
private def dataPins (base : Node) (c : Cell n) (suffix : String) : StateM Builder (Array Pin) := do
  let data ← emit base ("D" ++ suffix) c.gate.expression
  if c.enable matches .constant true then return #[data]
  return #[data, ← emit base ("EN" ++ suffix) c.enable]

/-- A scalar latch or flip-flop with a separate Q wire. -/
def addCell (c : Cell n) (keep : Std.HashSet Nat) (change : Change) : StateM Builder Unit := do
  let base := metadata c.gate keep change
  let data ← dataPins base c ""
  let (symbol,title) := match c.trigger with
    | .latch => (Symbol.latch,"Latch")
    | .edge .. => (.register,"DFF")
  let init := c.initial.map (fun b => if b then "1" else "0")
  addNode {base with
    symbol, title, detail := "Initial Q = " ++ init.getD "X",
    inputs := data ++ controls c.trigger, outputs := #[⟨c.gate.target.val,"Q",none⟩]}

/-- A RAM block groups exactly the storage lanes recovered by the exporter.
Enables and next-state logic remain visible for each lane. -/
def addMemory (mem : Memory n) (keep : Std.HashSet Nat) (changes : Std.HashMap Nat Change) :
    StateM Builder Unit := do
  let some first := mem.rows.head?.bind List.head? | return
  let mut inputs := controls first.trigger
  let mut outputs := #[]
  let mut kept := false
  let mut change := Change.same
  for row in mem.rows, r in [:mem.rows.length] do
    for cell in row, i in [:row.length] do
      let g := cell.gate
      let base := metadata g keep (changes.getD g.target.val .same)
      kept := kept || base.kept
      if base.change != .same then change := .rewritten
      let suffix := s!"{r}.{i}"
      inputs := inputs ++ (← dataPins base cell suffix)
      outputs := outputs.push ⟨g.target.val,"Q" ++ suffix,none⟩
  addNode {
    symbol := .memory, title := s!"RAM {mem.rows.length}×{mem.width}",
    path := first.gate.output.name, inputs, outputs, kept, change,
    origin := first.gate.output.origin, detail := "Pins use row and lane ordinals"}

open Hierarchy

/-- Show a port in its original direction, keeping alias information on the pin. -/
def addTerminal (pin : Pin) (input kept : Bool) (info : PortInfo) : StateM Builder Unit :=
  addNode {
    symbol := if input then .input else .output
    title := pin.label, path := info.path, origin := info.origin
    detail := info.name, kept
    inputs := if input then #[] else #[pin]
    outputs := if input then #[pin] else #[] }

/-- A child node connects its parent's nets by the original port order. -/
private def instanceNode (child : Boundary n) : Node := Id.run do
  let mut inputs := #[]
  let mut outputs := #[]
  for port in child.ports do
    for (i,name) in port.bits do
      let pin : Pin := ⟨i.val,name,none⟩
      if port.input then inputs := inputs.push pin else outputs := outputs.push pin
  return {symbol := .instance, path := child.info.path, title := child.label,
          child := some child.id.index, kept := child.dontTouch, origin := child.info.origin,
          detail := child.info.entity, inputs, outputs}

/-- Every representation shares hierarchy traversal, crossing ports,
terminal validation and the child links used by Infoview navigation. -/
def buildSheets (parts : List (Block n α))
    (draw : Block n α → Array Node → StateM Builder Unit)
    (namesFor : Block n α → Array Node → Std.HashMap Nat String) :
    Except String (Array Sheet) := do
  let mut children : Std.HashMap Nat (Array Node) := {}
  let mut result := #[]
  for part in routeBlocks parts do
    let id := part.id.index
    let build := draw part (children.getD id #[])
    let nodes := (build.run {next := n}).2.nodes
    let wires ← connect nodes
    let parent := part.parent.map (·.index)
    result := result.push {
      id, parent, nodes, wires, entity := part.info.entity, names := namesFor part nodes
      path := part.info.path, kept := part.dontTouch }
    if let some k := parent then
      children := children.insert k ((children.getD k #[]).push (instanceNode part.toBoundary))
  return result

end LeanVHDL.CircuitIR.Netlist.Schematic
