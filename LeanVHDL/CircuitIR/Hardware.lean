/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Machine
import LeanVHDL.CircuitIR.Resolved.Extract

/-!
# Choosing a circuit representation

Elaboration produces one checked hierarchy. External pads and shared
signals require the resolved model. A design with explicit releases also
needs it when ordinary Boolean lowering cannot encode the data. Both
models retain their own checked schedule and evaluation contract.
-/

namespace LeanVHDL.CircuitIR

open ResolvedCore

/-- A circuit with its evaluation domain explicit in the constructor. -/
inductive Hardware where
  | binary (machine : Netlist.Machine)
  | resolved (machine : Resolved.Machine)

namespace Hardware

/-- Detect external pads and independent contributors before alias collapse. -/
private def shared (d : Semantic.Concurrent.Design) : Bool := Id.run do
  let lib := d.program.behavior.library
  for obj in d.objects do
    if obj.owner != d.root || lib.names.declarations[obj.declaration.index]!.kind != .port then continue
    if let some (.object port) := lib.bindings[obj.declaration.index]?.join then
      if port.mode == .inout then return true
  let mut seen : Std.HashSet (Nat × List Nat) := {}
  for driver in d.drivers do
    let key := (driver.target.object.index,driver.target.path)
    if seen.contains key then return true
    seen := seen.insert key
  for port in d.converted do
    if port.conversion.outward.isNone then continue
    for leaf in port.selection.leaves do
      let key := (leaf.object.index,leaf.path)
      if seen.contains key then return true
      seen := seen.insert key
  for link in d.connections do
    let obj := d.objects[link.formal.object.index]!
    let some (.object port) := lib.bindings[obj.declaration.index]?.join | continue
    unless [.out,.buffer,.inout].contains port.mode do continue
    let key := (link.actual.object.index,link.actual.path)
    if seen.contains key then return true
    seen := seen.insert key
  return false

/-- Compile one elaborated design without weakening either model's checks.
Only an explicit high-impedance path can replace a failed Boolean extraction. -/
def compile (files : List SourceFile) (top : Semantic.Concurrent.Top)
    (genericMap : Option String := none) (encoding := Netlist.StateEncoding.binary) :
    Except String Hardware := do
  let checked ← Netlist.Machine.elaborate files top genericMap
  let format := SourceFile.formatDiagnostics files top.entity
  if shared checked.design then return .resolved (← (Resolved.extract checked).mapError format)
  match Netlist.generateMachine checked encoding with
  | .ok m => return .binary m
  | .error errors =>
    if let .ok m := Resolved.extract checked then
      if m.hasRelease then return .resolved m
    throw (format errors)

/-- Evaluate a settled sample. Stateful machines require an input history. -/
def eval (circuit : Hardware) (bits : String) : Except String String := do
  match circuit with
  | .resolved m => m.eval bits
  | .binary m =>
    unless m.cells.isEmpty do throw "clocked or latched circuit requires an input history"
    m.logic.program.evalBits bits

end Hardware
end LeanVHDL.CircuitIR
