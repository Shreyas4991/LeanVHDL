/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Machine
import LeanVHDL.ResolvedCore.Semantic.Concurrent.API

/-!
# Signal identities at component boundaries

Every elaborated IEEE scalar leaf gets a local driving slot. Direct input
and bidirectional associations redirect reads to the enclosing effective
value. Output contributions remain separate until the receiving signal
resolves them. This preserves the local readback of an OUT port.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore hiding Design Expr Value

open Semantic Concurrent

namespace Lowering

/-- Fail at the VHDL source site before constructing a partial circuit. -/
def reject (message : String) (origin : Origin := {}) : Result α :=
  errorAt origin .unsupported ("resolved RTL: " ++ message)

/-- The profile recognizes the actual IEEE function declaration. A
user-defined resolver with the same spelling has different semantics. -/
private def resolution (d : Design) (leaf : SignalLeaf) (origin : Origin) : Result Bool := do
  let some (id, shape, _) := leafResolution d leaf | return false
  let .callable fn ← Behavior.binding d.program.behavior.library id
    | reject "missing resolver" origin
  unless fn.primitive == some "resolved" && shape.components.isEmpty do
    reject "only scalar IEEE resolution is supported" origin
  return true

/-- Decode one literal by the IEEE enumeration order. -/
def level (v : Semantic.Value) (origin : Origin) : Result Logic := do
  let .enumeration k := v | reject "expected a logic literal" origin
  let some value := Logic.all[k]? | reject "invalid logic position" origin
  return value

/-- Record every lane in declaration and left-to-right element order. -/
private def objectSignals (d : Design) (id : ObjectId) : Result (Array Signal) := do
  let obj := d.objects[id.index]!
  let lib := d.program.behavior.library
  let decl ← lib.names.getDeclaration obj.declaration
  let .object binding ← Behavior.binding lib obj.declaration | reject "missing object" decl.origin
  let kind := obj.subtype.type.template
  unless kind == Builtin.logic || kind == Builtin.logicVector do
    reject "expected an IEEE logic scalar or vector" decl.origin
  if decl.kind == .port && binding.mode == .linkage then reject "LINKAGE port" decl.origin
  let some initial := obj.initial | reject "missing initial state" decl.origin
  let values ← flattenValue d.limits.maxDepth obj.subtype initial
  let leaves ← objectLeaves d id
  unless values.length == leaves.length do reject "initial width mismatch" decl.origin
  let path := d.instances[obj.owner.index]!.objectPath decl
  let mut result := #[]
  for leaf in leaves, v in values do
    let suffix := leaf.path.foldl (fun name i => name ++ s!"[ordinal:{i}]") ""
    let info : PortInfo := {
      name := decl.name.spelling, path := path ++ suffix, mode := binding.mode
      typeName := lib.types[kind.index]!.name, origin := decl.origin
      source := some id, selection := leaf.path, subtype := some obj.subtype }
    result := result.push {
      leaf, info, boundary := obj.owner == d.root && decl.kind == .port
      resolved := ← resolution d leaf decl.origin, initial := ← level v decl.origin }
  return result

/-- A common index space for all processes and connections. -/
structure Layout where
  /-- Elaborated declarations and source positions. -/
  design : Design
  /-- Local driving slots. -/
  signals : Array Signal
  /-- Slot providing each local signal's effective value. -/
  effective : Fin signals.size → Fin signals.size

/-- Lookup by elaborated identity, never by identifier spelling. -/
def indexOf (signals : Array Signal) (leaf : SignalLeaf) : Result (Fin signals.size) := do
  let some i := signals.findFinIdx? (·.leaf == leaf) | reject "signal absent from layout"
  return i

/-- Stop at the first port whose effective value is its own drive. -/
private def readIndex (d : Design) (signals : Array Signal) (i : Fin signals.size) :
    Result (Fin signals.size) := do
  let mut current := i
  for _ in [:d.connections.size + 1] do
    let s := signals[current]
    unless [.in_, .inout].contains s.info.mode do return current
    let some link := d.connections.find? (·.formal == s.leaf) | return current
    current ← indexOf signals link.actual
  reject "cyclic port association"

/-- Construct and validate the signal layout before lowering any gate. -/
def layout (d : Design) : Result Layout := do
  if !d.converted.isEmpty then reject "mixed conversions and resolved buses"
  if d.instances.any (fun node => node.kind matches .unbound ..) then reject "unbound component"
  let mut signals := #[]
  for obj in d.objects, i in [:d.objects.size] do
    if obj.class_ == .signal then signals := signals ++ (← objectSignals d ⟨i⟩)
    else unless [.constant, .generic_, .loopParameter].contains obj.class_ do
      reject "only signals and static objects are supported"
  let effective ← Vector.ofFnM (readIndex d signals)
  return ⟨d, signals, effective.get⟩

/-- Bind a static VHDL name to its scalar lanes. A read follows the
effective port value. An assignment always addresses the local drivers. -/
def Layout.select (l : Layout) (owner : InstanceId) (e : Semantic.Expr) (read : Bool) :
    Result (List (Fin l.signals.size)) := do
  let selected ← selectSignal l.design owner e
  selected.leaves.mapM fun leaf => do
    let i ← indexOf l.signals leaf
    return if read then l.effective i else i

end Lowering

end LeanVHDL.CircuitIR.Resolved
