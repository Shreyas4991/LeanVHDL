/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Hierarchy

/-!
# Signals shared across entity boundaries

A library package signal can connect siblings without appearing in either
entity's port list. Trace each net from its unique driver to its readers,
adding a private port only where a declared port does not already carry
the net. The least common ancestor makes the connection locally.
-/

namespace LeanVHDL.CircuitIR.Netlist.Hierarchy

open ResolvedCore

/-- Include storage controls even if no data equation reads them. -/
def cellInputs (cell : Cell n) : List (Fin n) :=
  let data := cell.gate.expression.dependencies ++ cell.enable.dependencies
  match cell.trigger with
  | .latch => data
  | .edge clk rst => clk.pin :: (rst.toList.map (·.1.pin) ++ data)

/-- All drivers originating in this entity, excluding child outputs. -/
def Part.targets (part : Part n) : List (Fin n) :=
  part.seeds.map Prod.fst ++ part.gates.map (·.target) ++ part.cells.map (·.gate.target)

/-- Include public outputs when determining the signals to route. -/
def Block.reads (part : Block n α) : List (Fin n) :=
  part.operands ++ (part.ports.filter (!·.input)).flatMap (·.pins)

/-- Pass the binary equations to the common module linker. -/
def Part.block (part : Part n) : Block n (Part n) :=
  {toBoundary := part.toBoundary, targets := part.targets, logic := part
   operands := part.gates.flatMap (·.expression.dependencies) ++ part.cells.flatMap cellInputs}

/-- The linker treats public outputs as observations of the Boolean body. -/
def Part.reads (part : Part n) : List (Fin n) := part.block.reads

/-- Paths list the innermost retained entity first. -/
private abbrev Paths := Std.HashMap Nat (List Nat)

/-- Index the paths to each entity and each net's driver. An external
input has the root as its source. -/
private def paths (parts : List (Block n α)) : Paths × Paths := Id.run do
  let mut scopes : Paths := {}
  let mut drivers : Paths := {}
  for part in parts.reverse do
    let path := part.id.index :: (part.parent.map fun p => scopes[p.index]!).getD []
    scopes := scopes.insert part.id.index path
    for pin in part.targets do drivers := drivers.insert pin.val path
    if part.parent.isNone then
      for port in part.ports do
        if port.input then
          for pin in port.pins do drivers := drivers.insert pin.val path
  return (scopes,drivers)

/-- The path from a driver to its reader first leaves the driving
subtree through outputs and then enters the reading subtree through inputs. -/
private def crossings (source sink : List Nat) : List (Nat × Bool) :=
  let outputs := source.takeWhile (!sink.contains ·)
  let inputs := sink.takeWhile (!source.contains ·)
  outputs.map (·,false) ++ inputs.map (·,true)

/-- Add a crossing at most once per entity and net. Include otherwise
unused inputs so their actuals still have drivers in the caller. -/
def routeBlocks (parts : List (Block n α)) : List (Block n α) := Id.run do
  let (scopes,drivers) := paths parts
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut links : Std.HashMap Nat (List (Verilog.Port n)) := {}
  for part in parts do
    for port in part.ports do
      for pin in port.pins do seen := seen.insert (part.id.index,pin.val)
  for part in parts do
    let sink := scopes[part.id.index]!
    let inputs := (part.ports.filter (·.input)).flatMap (·.pins)
    for pin in part.reads ++ inputs do
      let some source := drivers[pin.val]? | continue
      if source.head? == sink.head? then continue
      for (id,input) in crossings source sink do
        if seen.contains (id,pin.val) then continue
        seen := seen.insert (id,pin.val)
        let ports := links.getD id []
        let port : Verilog.Port n := ⟨s!"_link{ports.length}",input,none,[pin],[],false⟩
        links := links.insert id (port :: ports)
  return parts.map fun p => {p with ports := p.ports ++ (links.getD p.id.index []).reverse}

/-- Carry the added crossing ports back to the Boolean implementation. -/
def route (parts : List (Part n)) : List (Part n) :=
  (routeBlocks (parts.map Part.block)).map fun b => {b.logic with ports := b.ports}

end LeanVHDL.CircuitIR.Netlist.Hierarchy
