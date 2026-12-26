/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Schematic.Equations

/-!
# Shared wires and bidirectional terminals in the netlist viewer

Each contribution to a shared wire ends at a separate input of a resolution
symbol. An external pad has an additional input for the environment and
an output for the observed level. The ordinary sheet linker can therefore
check every terminal, including feedback through clocked drivers.
-/

namespace LeanVHDL.CircuitIR.Netlist.Schematic

open Resolved

/-- Add a local output to an expression node and return the pin seen by its consumer. -/
private def operation (node : Node) (role : String) : StateM Builder Pin := do
  let pin ← destination node
  addNode {node with outputs := #[pin]}
  return {pin with label := role}

/-- Keep exact equality visible when the predicate tests a nonbinary level. -/
private def term (base : Node) (role : String) : Term n → StateM Builder Pin
  | .read i => do
    let pin : Pin := ⟨i.val,role,none⟩
    if base.outputs.isEmpty then return pin
    operation {base with symbol := .buffer, title := "BUF", inputs := #[pin]} role
  | .literal v => operation {base with symbol := .literal, title := String.singleton v.toChar} role
  | .inv x => do
    let a ← term {base with outputs := #[]} "A" x
    operation {base with symbol := .inverter, title := "NOT", inputs := #[a]} role
  | .binary op x y => do
    let child := {base with outputs := #[]}
    let gate := match op with
      | .and => Binary.and
      | .or => Binary.or
      | .xor => Binary.xor
    let pins := #[← term child "A" x, ← term child "B" y]
    operation {base with symbol := .binary gate, title := binaryName gate, inputs := pins} role
  | .select c v a b => do
    let child := {base with outputs := #[]}
    let pins := #[← term child "yes" a, ← term child "no" b, ← term child "S" c]
    let symbol := if v == .one then Symbol.mux else .selectLevel
    operation {base with symbol, title := s!"MUX S = {v.toChar}", inputs := pins} role

/-- Registers drive their own contributions, including a stored release. -/
private def contribution (base : Node) (d : Driver n) (optimize : Bool) : StateM Builder Pin := do
  let after := d.expression true base.kept
  let change := if after = d.data then Change.same else .rewritten
  let base := {base with change, origin := d.origin}
  let x := if optimize then after else d.data
  let some r := d.register | return ← term base "drive" x
  let data ← term {base with outputs := #[]} "D" x
  let clock : Pin := ⟨r.clock.val, if r.rising then "CLK ↑" else "CLK ↓",none⟩
  operation {base with
    symbol := .register, title := "DFF", inputs := #[data,clock]
    detail := s!"initial {r.initial.toChar}"} "drive"

/-- A singleton equation can go straight to its destination. A shared
signal receives one fresh intermediate per contributor. -/
private def equation (base : Node) (e : Equation n) (optimize : Bool) : StateM Builder Unit := do
  let pad := e matches .pad _
  if !pad then
    if let [d] := e.drivers then
      discard (contribution base d optimize)
      return
  let child := {base with outputs := #[]}
  let mut inputs := #[]
  for d in e.drivers, i in [:e.drivers.length] do
    let pin ← contribution child d optimize
    inputs := inputs.push {pin with label := s!"drive {i+1}"}
  if pad then
    let ext ← operation {child with symbol := .input, title := base.title ++ " ext"} "external"
    inputs := inputs.push ext
  addNode {base with symbol := .resolve, title := "RESOLVE", inputs, detail := "IEEE 1164"}

/-- Use exactly the same directional terminals and lane order as Verilog. -/
private def draw (m : Resolved.Machine) (keep : Std.HashSet Nat) (optimize : Bool)
    (part : Module m.signals.size) (children : Array Node) : StateM Builder Unit := do
  for port in part.ports do
    for (i,name) in port.bits do
      let info := m.signals[i].info
      let pin : Pin := ⟨i.val,name,none⟩
      addTerminal pin port.input (keep.contains i.val) info
  for node in children do addNode node
  for (i,e) in part.logic do
    let info := m.signals[i].info
    let base : Node := {
      symbol := .buffer, path := info.path, title := info.name, origin := info.origin
      outputs := #[⟨i.val,info.name,none⟩], kept := keep.contains i.val }
    equation base e optimize

/-- Both views retain source identities and the same hierarchy. -/
def resolvedDiagram (m : Resolved.Machine) (plan : Plan m.signals.size) : Except String Diagram := do
  let mut names : Std.HashMap Nat String := {}
  for s in m.signals, i in [:m.signals.size] do
    names := names.insert i s!"{s.info.path} · {s.info.typeName}"
  let sheets := fun flag => buildSheets plan.modules (draw m plan.keep flag) (fun _ _ => names)
  return {root := m.source.owner.index, original := ← sheets false, optimized := ← sheets true
          stats := plan.stats}

end LeanVHDL.CircuitIR.Netlist.Schematic
