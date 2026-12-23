/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Schematic.Build
import LeanVHDL.Widgets.Netlist.Crossings

/-!
# Automatic layout of logic schematics

Signal flow runs from left to right. The layout ranks acyclic logic in
dependency order and breaks feedback at a storage element or a child
boundary. The corresponding wires are drawn on return tracks. Layout
operates on one module at a time and never changes the graph.
-/

namespace LeanVHDL.Widgets.Netlist

open CircuitIR.Netlist.Schematic

/-- A symbol's frame, including its captions and terminal rows. -/
structure Box where
  /-- Left edge in diagram units. -/
  x : Nat
  /-- Top edge in diagram units. -/
  y : Nat
  /-- Vertical extent, scaled for multi-pin blocks. -/
  height : Nat
  /-- Logical column before any routing space is inserted. -/
  column : Nat
  /-- Wire tracks already allocated to inputs above this box. -/
  inputBase : Nat
  /-- Wire tracks already allocated to outputs above this box. -/
  outputBase : Nat
  deriving Inhabited

/-- Full drawing dimensions and geometry indexed by graph node and edge. -/
structure Layout where
  /-- Horizontal extent including wire bends. -/
  width : Nat
  /-- Vertical extent including feedback and bypass lanes. -/
  height : Nat
  /-- Symbol frames in node order. -/
  boxes : Array Box
  /-- SVG paths between corresponding terminals, in wire order. -/
  routes : Array String
  /-- Actual branch points on shared nets. -/
  junctions : List (Nat × Nat)

/-- Left and right terminals span the same horizontal distance for every symbol. -/
def boxWidth : Nat := 144

/-- Keep each column's terminals on one grid. A block with unequal input
and output counts centers the smaller side to the nearest pin row. -/
def terminalY (box : Box) (count slot : Nat) : Nat :=
  let rows := (box.height - 58) / 18
  box.y + 38 + 18 * (slot + (rows - count) / 2)

/-- Visit each operand once. If no input is ready, resume at a storage
element or child module and route its outstanding inputs as feedback. -/
private def rankNodes (sheet : Sheet) : Array Nat := Id.run do
  let n := sheet.nodes.size
  let mut ranks := Array.replicate n 0
  let mut pending := sheet.nodes.map (·.inputs.size)
  let mut users : Array (Array Nat) := Array.replicate n #[]
  for e in sheet.wires do users := users.modify e.driver (·.push e.sink)
  let mut ready := #[]
  let mut cuts := #[]
  for node in sheet.nodes, i in [:n] do
    if node.inputs.isEmpty then ready := ready.push i
    else if node.symbol matches .latch | .register | .memory | .instance then cuts := cuts.push i
  let mut done := Array.replicate n false
  for _ in [:n] do
    while ready.isEmpty && !cuts.isEmpty do
      let i := cuts.back!
      cuts := cuts.pop
      unless done[i]! do ready := ready.push i
    let some i := ready.back? | break
    ready := ready.pop
    done := done.set! i true
    let level := ranks[i]! + 1
    for j in users[i]! do
      if done[j]! then continue
      pending := pending.modify j (· - 1)
      if pending[j]! == 0 then ready := ready.push j
      ranks := ranks.modify j (max level ·)
  return ranks

/-- Place output ports together, including direct connections. -/
private def columns (sheet : Sheet) : Array Nat := Id.run do
  let ranks := rankNodes sheet
  let mut last := 1
  for node in sheet.nodes, r in ranks do
    if node.symbol != .output then last := max last (r + 1)
  return ranks.mapIdx fun i r => if sheet.nodes[i]!.symbol == .output then last else r

/-- Leave room for a four-unit bridge on either side of a track. -/
private def pitch : Nat := 11

/-- Each source terminal gets a distinct vertical track. Reserve a
separate bank for returning wires on the receiving side of each column. -/
private def offsets (sheet : Sheet) (ranks : Array Nat) (count : Nat) :
    Array Nat × Nat := Id.run do
  let mut space := Array.replicate (count + 1) 0
  for node in sheet.nodes, r in ranks do
    space := space.modify r (· + node.inputs.size)
    space := space.modify (r + 1) (· + node.outputs.size)
  let mut left := #[]
  let mut x := 0
  for r in [:count] do
    x := x + max (if r == 0 then 40 else 88) (30 + pitch * space[r]!)
    left := left.push x
    x := x + boxWidth
  return (left,x + max 40 (30 + pitch * space[count]!))

/-- Shift a column by half a pin row if an incoming segment would
overlap a different net leaving the preceding column. All pins in a
column have the same phase, so one shift clears every such overlap. -/
private def stagger (sheet : Sheet) (boxes : Array Box) (count : Nat) : Array Box := Id.run do
  let mut byColumn : Array (Array Nat) := Array.replicate count #[]
  for box in boxes, i in [:boxes.size] do
    byColumn := byColumn.modify box.column (·.push i)
  let mut previous : Std.HashMap Nat Nat := {}
  let mut result := boxes
  for ids in byColumn do
    let mut shift := 0
    for i in ids do
      let pins := sheet.nodes[i]!.inputs
      for pin in pins, j in [:pins.size] do
        let y := terminalY boxes[i]! pins.size j
        if previous[y]?.any (· != pin.wire) then shift := 9
    previous := {}
    for i in ids do
      let box := {boxes[i]! with y := boxes[i]!.y + shift}
      result := result.set! i box
      let pins := sheet.nodes[i]!.outputs
      for pin in pins, j in [:pins.size] do
        previous := previous.insert (terminalY box pins.size j) pin.wire
  return result

/-- Center each column, reserving rows for the larger side of each block. -/
private def place (sheet : Sheet) : Array Box × Nat × Nat := Id.run do
  let ranks := columns sheet
  let count := ranks.foldl max 0 + 1
  let heights := sheet.nodes.map fun node =>
    58 + 18 * max 1 (max node.inputs.size node.outputs.size)
  let mut totals := Array.replicate count 0
  for r in ranks, h in heights do totals := totals.modify r (· + h + 14)
  let height := totals.foldl max 0 + 20
  let mut top := totals.map fun total => (height - total) / 2 + 11
  let (left,width) := offsets sheet ranks count
  let mut inputs := Array.replicate count 0
  let mut outputs := Array.replicate count 0
  let mut boxes := #[]
  for r in ranks, h in heights, node in sheet.nodes do
    boxes := boxes.push (Box.mk left[r]! top[r]! h r inputs[r]! outputs[r]!)
    inputs := inputs.modify r (· + node.inputs.size)
    outputs := outputs.modify r (· + node.outputs.size)
    top := top.modify r (· + h + 14)
  return (stagger sheet boxes count,width,height)

/-- Adjacent stages use a short orthogonal connection. Long connections
and feedback travel outside the symbol area on dedicated tracks. -/
private def route (sheet : Sheet) (boxes : Array Box) (e : Wire) (bottom : Nat) :
    Crossings.Route × Nat :=
  let a := boxes[e.driver]!
  let b := boxes[e.sink]!
  let x := a.x + boxWidth
  let y := terminalY a sheet.nodes[e.driver]!.outputs.size e.output
  let z := terminalY b sheet.nodes[e.sink]!.inputs.size e.input
  let net := sheet.nodes[e.driver]!.outputs[e.output]!.wire
  let bend := x + 16 + pitch * (a.outputBase + e.output)
  if b.column == a.column + 1 then
    (⟨net,[(x,y),(bend,y),(bend,z),(b.x,z)]⟩,bottom)
  else
    let right := b.x - 12 - pitch * (b.inputBase + e.input)
    (⟨net,[(x,y),(bend,y),(bend,bottom),(right,bottom),(right,z),(b.x,z)]⟩,bottom + pitch)

/-- Compute a stable layout shared by the Infoview and saved SVG. -/
def layout (sheet : Sheet) : Layout := Id.run do
  let (boxes,width,height) := place sheet
  let mut routes := #[]
  let mut bottom := height
  for wire in sheet.wires do
    let (path,next) := route sheet boxes wire bottom
    routes := routes.push path
    bottom := next
  let (paths,junctions) := Crossings.render routes
  return {boxes, width, height := bottom + 12, routes := paths, junctions}

end LeanVHDL.Widgets.Netlist
