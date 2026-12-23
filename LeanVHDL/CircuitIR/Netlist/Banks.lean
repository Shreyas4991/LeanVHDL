/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Storage

/-!
# Memory banks and enumerated state registers

The scalar network defines the transition of every stored bit. This pass
recovers the word boundaries of clocked arrays and the literal encodings of
state registers without changing those transitions. Reads refer to the same
Q pins in both views. The exporter uses the grouped writes for memory arrays.
-/

namespace LeanVHDL.CircuitIR.Netlist

open ResolvedCore

/-- An array with a common clock, one enable and one next value per lane. -/
structure Memory (n : Nat) where
  /-- Elaborated array, unique across generated instances. -/
  source : ObjectId
  /-- Original VHDL bounds, including nonzero and descending ranges. -/
  bounds : Semantic.Concurrent.Bounds
  /-- Common sampling edge for all write ports. -/
  clock : Control n
  /-- Word width after lowering composite elements. -/
  width : Nat
  /-- Rows in left-to-right VHDL order, most significant lane first. -/
  rows : List (List (Cell n))

/-- Group exactly the bits of a rectangular array. A mixed-clock object or
one with an asynchronous reset keeps its original scalar implementation. -/
private def memory? (d : Semantic.Concurrent.Design) (id : ObjectId)
    (cells : List (Cell n)) : Option (Memory n) := do
  let obj ← d.objects[id.index]?
  let [bounds] := obj.subtype.indices | none
  let depth ← bounds.length
  guard (depth > 0 && cells.length % depth == 0)
  let width := cells.length / depth
  let .edge clock none := (← cells.head?).trigger | none
  guard (cells.all fun c => match c.trigger with
    | .edge clk none => clock == clk
    | _ => false)
  let indexed := cells.any fun c => c.gate.assignments.any fun a =>
    !Semantic.staticName d.limits.maxDepth a.target
  let vector := Semantic.Builtin.packedVector obj.subtype.type.template
  guard (width > 1 || indexed || (!vector && obj.class_ == .variable))
  let sorted := cells.mergeSort fun a b => a.gate.target.val ≤ b.gate.target.val
  let mut remaining := sorted
  let mut chunks := []
  for _ in [:depth] do
    chunks := remaining.take width :: chunks
    remaining := remaining.drop width
  let rows := chunks.reverse
  guard (rows.length == depth)
  for (row,i) in rows.zipIdx do
    guard (row.all fun c => c.gate.output.selection.head? == some i)
  return {source := id,bounds,clock,width,rows}

/-- Infer word arrays in a single module, preserving statement write priority. -/
def inferMemories (d : Semantic.Concurrent.Design) (cells : List (Cell n)) : List (Memory n) :=
  let ids := (cells.filterMap (·.gate.output.source)).eraseDups
  ids.filterMap fun id => memory? d id (cells.filter (·.gate.output.source == some id))

/-- Expose the technology-independent memory view to downstream clients. -/
def Machine.memories (m : Machine) : List (Memory m.logic.program.nets.size) :=
  inferMemories m.logic.program.source.design m.cells

/-- A state register with an explicit mapping from literal position to stored bits. -/
structure StateRegister (n : Nat) where
  /-- Elaborated process variable or signal. -/
  source : ObjectId
  /-- Physical state bits and their next-state equations. -/
  lanes : List (Cell n)
  /-- Literal names and codes in the VHDL type's declaration order. -/
  codes : List (String × List Bool)

/-- Extract the encoded state and transitions for each scalar enumeration.
This also covers controllers with a separate combinational next-state signal. -/
def Machine.stateRegisters (m : Machine) : List (StateRegister m.logic.program.nets.size) :=
  let d := m.logic.program.source.design
  let lib := d.program.behavior.library
  let ids := (m.cells.filterMap (·.gate.output.source)).eraseDups
  ids.filterMap fun id => do
    let type := (← d.objects[id.index]?).subtype.type.template
    let count ← Lowering.states lib type
    let .enumeration lits := lib.types[type.index]!.shape | none
    let lanes := (m.cells.filter (·.gate.output.source == some id)).mergeSort
      fun a b => a.gate.target.val ≤ b.gate.target.val
    let mode := if lanes.length == count && count > 1 then StateEncoding.oneHot else .binary
    guard (lanes.length == Lowering.bitWidth lib mode type)
    let codes ← lits.zipIdx.mapM fun (name,i) => do
      let bits ← (Lowering.encodeValue lib mode type (.enumeration i)).toOption
      return (name.spelling,bits)
    return {source := id,lanes,codes}

end LeanVHDL.CircuitIR.Netlist
