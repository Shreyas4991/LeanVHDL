/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Verilog

/-!
# Logical schematics of extracted circuits

A schematic has one sheet per retained instance. Every terminal carries a
checked wire number or a local number for an intermediate expression.
Nodes preserve the VHDL sources of drivers and declarations. The graph
contains no editor state or drawing coordinates.
-/

namespace LeanVHDL.CircuitIR.Netlist.Schematic

open ResolvedCore

/-- A terminal in left-to-right connection order. -/
structure Pin where
  /-- Global net index or a local intermediate starting after the last net. -/
  wire : Nat
  /-- Input role or port name. -/
  label : String
  /-- Distinguishes two formal inputs bound to the same actual wire. -/
  formal : Option (Nat × List Nat) := none
  deriving Inhabited, BEq

/-- The drawing distinguishes primitive operators from multi-pin blocks. -/
inductive Symbol where
  | input | output | literal | buffer | inverter | binary (op : Binary)
  | mux | resolve | selectLevel | arithmetic | rom | latch | register | memory | instance
  deriving Inhabited, BEq

/-- Relationship of a driver to its counterpart after optimization. -/
inductive Change where
  | same | rewritten | removed
  deriving Inhabited, BEq

/-- A driver, an interface terminal or a retained child instance. -/
structure Node where
  /-- Family of schematic symbol. -/
  symbol : Symbol
  /-- Short operation or component name. -/
  title : String
  /-- Signal or instance path used for selection. -/
  path : String
  /-- Inputs in operand order, including clocks, enables and resets. -/
  inputs : Array Pin := #[]
  /-- Driven wires, including each output of a child instance. -/
  outputs : Array Pin := #[]
  /-- Child sheet of a hierarchical instance. -/
  child : Option Nat := none
  /-- True when synthesis must preserve this structure. -/
  kept : Bool := false
  /-- Difference between the two versions of the driving equation. -/
  change : Change := .same
  /-- Declaration or assignment to reveal in the original design. -/
  origin : Origin := {}
  /-- Additional information about arithmetic or storage semantics. -/
  detail : String := ""
  deriving Inhabited

/-- A connection between two particular terminals on the same sheet. -/
structure Wire where
  /-- Index of the driving node. -/
  driver : Nat
  /-- Output slot on that node. -/
  output : Nat
  /-- Index of the consuming node. -/
  sink : Nat
  /-- Input slot on that node. -/
  input : Nat
  deriving Inhabited, BEq

/-- One elaborated instance, including its interface to its parent. -/
structure Sheet where
  /-- Original instance number. -/
  id : Nat
  /-- Nearest retained parent, absent on the top sheet. -/
  parent : Option Nat
  /-- Hierarchical VHDL instance path. -/
  path : String
  /-- Entity name before any Verilog renaming. -/
  entity : String
  /-- Whole-instance protection, including all descendants. -/
  kept : Bool
  /-- Driver and interface symbols. -/
  nodes : Array Node
  /-- One edge per input terminal. -/
  wires : Array Wire
  /-- Actual signals as seen in this module, indexed by checked wire number. -/
  names : Std.HashMap Nat String := {}
  deriving Inhabited

/-- Original and optimized equations for a single validated partition. -/
structure Diagram where
  /-- Top selected by elaboration. -/
  root : Nat
  /-- Sheets before propagation, sharing or pruning. -/
  original : Array Sheet
  /-- Sheets after the same optimization pass used by Verilog export. -/
  optimized : Array Sheet
  /-- Design-wide counts before local expression sharing in the emitter. -/
  stats : OptimizationStats

/-- Connect operands by identity, independent of source order and feedback.
Prefer the original formal for aliased inputs, just as the emitter does. -/
def connect (nodes : Array Node) : Except String (Array Wire) := do
  let mut sources : Std.HashMap Nat (Nat × Nat) := {}
  let mut formals : Std.HashMap (Nat × Nat × List Nat) (Nat × Nat) := {}
  for node in nodes, i in [:nodes.size] do
    for pin in node.outputs, j in [:node.outputs.size] do
      if let some (other,_) := sources[pin.wire]? then
        unless node.symbol == .input && nodes[other]!.symbol == .input do
          throw s!"multiple drivers of wire {pin.wire} on {node.path}"
      sources := sources.insertIfNew pin.wire (i,j)
      if let some (obj,sel) := pin.formal then
        formals := formals.insert (pin.wire,obj,sel) (i,j)
  let mut edges := #[]
  for node in nodes, i in [:nodes.size] do
    for pin in node.inputs, j in [:node.inputs.size] do
      let formal := pin.formal.bind fun (obj,sel) => formals[(pin.wire,obj,sel)]?
      let some (a,b) := formal.orElse (fun _ => sources[pin.wire]?)
        | throw s!"missing driver of wire {pin.wire} on {node.path}"
      edges := edges.push ⟨a,b,i,j⟩
  return edges

end LeanVHDL.CircuitIR.Netlist.Schematic
