/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.CircuitIR.Netlist.Model
import LeanVHDL.ResolvedCore.Semantic.Concurrent.API

/-!
# Mapping the elaborated hierarchy to Boolean nets

This pass assigns each scalar signal a view and follows port connections to
their unique source. The same catalogue supplies combinational expressions,
clock and reset identities, and the flattened top-level interface.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering
open ResolvedCore

/-- Reject a construct outside the supported hardware subset at its VHDL origin. -/
def fail (message : String) (origin : Origin := {}) : Result α :=
  .error [{code := .unsupported, message := "RTL generator: " ++ message, origin}]

/-- Scalar types with a strong two-state encoding. -/
def scalarType (type : TypeId) : Bool :=
  [Semantic.Builtin.boolean, Semantic.Builtin.bit, Semantic.Builtin.logic].contains type

/-- Check both possible values against the elaborated scalar constraint. -/
def fullBooleanDomain (library : Semantic.Library)
    (subtype : Semantic.Concurrent.SubtypeInstance) : Bool :=
  let firstBit := if subtype.type.template == Semantic.Builtin.logic then 2 else 0
  Semantic.Concurrent.valueInSubtype library 1024 subtype (.enumeration firstBit) &&
    Semantic.Concurrent.valueInSubtype library 1024 subtype (.enumeration (firstBit+1))

/-- Decode a literal without collapsing weak or unknown logic levels. -/
def bitValue (type : TypeId) (value : Semantic.Value) (origin : Origin := {}) :
    Result Bool :=
  match type == Semantic.Builtin.logic, value with
  | true, .enumeration 2 => pure false
  | true, .enumeration 3 => pure true
  | false, .enumeration 0 =>
    if type == Semantic.Builtin.bit || type == Semantic.Builtin.boolean then pure false
    else fail "non-Boolean value" origin
  | false, .enumeration 1 =>
    if type == Semantic.Builtin.bit || type == Semantic.Builtin.boolean then pure true
    else fail "non-Boolean value" origin
  | _, _ => fail "value is outside the strong two-state Boolean abstraction" origin

/-- Retain the source name and ordinal path of one elaborated leaf. -/
def view (checked : Semantic.Concurrent.CheckedDesign)
    (leaf : Semantic.Concurrent.SignalLeaf) : Result View := do
  let design := checked.design
  let some object := design.objects[leaf.object.index]? | fail "missing signal object"
  let library := design.program.behavior.library
  let declaration ← library.names.getDeclaration object.declaration
  let some (.object binding) := library.bindings[object.declaration.index]?.join
    | fail "missing signal binding"
  let some selected := Semantic.Concurrent.scalarSubtype design leaf | fail "missing scalar subtype"
  if !scalarType selected.type.template then
    fail "signal leaf is not boolean, bit or std_logic" declaration.origin
  if !fullBooleanDomain library selected then
    fail "constrained scalar signal excludes a Boolean value" declaration.origin
  if declaration.kind == .port && binding.mode == .inout then
    fail "bidirectional ports require a resolution model" declaration.origin
  let some owner := design.instances[object.owner.index]? | fail "missing signal owner"
  let suffix := leaf.path.foldl (fun s index => s ++ s!"[ordinal:{index}]") ""
  let typeName := (library.types[selected.type.template.index]?).map (·.name) |>.getD ""
  return {leaf, info := {
    name := declaration.name.spelling, typeName, mode := binding.mode,
    path := owner.objectPath declaration ++ suffix,
    origin := declaration.origin, source := some leaf.object, selection := leaf.path,
    subtype := some object.subtype }}

/-- Connections form wire equivalence classes, including nested port maps.
All spellings and source leaves remain as views of the same net. -/
def catalog (checked : Semantic.Concurrent.CheckedDesign) : Result (Array Net) := do
  let design := checked.design
  let mut views : Array View := #[]
  for index in [:design.objects.size] do
    if design.objects[index]!.class_ != .signal then continue
    for leaf in ← Semantic.Concurrent.objectLeaves design ⟨index⟩ do
      views := views.push (← view checked leaf)
  let mut labels := (Array.range views.size)
  -- Mark the receiving end before collapsing ports. An input receives its
  -- actual's value, whereas an output or buffer drives the actual.
  let mut receives := Array.replicate views.size false
  for connection in design.connections do
    let some a := (List.range views.size).find? (fun i => views[i]!.leaf == connection.formal)
      | fail "formal connection leaf is absent"
    let some b := (List.range views.size).find? (fun i => views[i]!.leaf == connection.actual)
      | fail "actual connection leaf is absent"
    let sink := if views[a]!.info.mode == .in_ then a else b
    if receives[sink]! || design.drivers.any (·.target == views[sink]!.leaf) then
      fail "multiple drivers need a resolution model" views[sink]!.info.origin
    receives := receives.set! sink true
    let x := labels[a]!
    let y := labels[b]!
    labels := labels.map (fun label => if label == x || label == y then min x y else label)
  let mut nets : Array Net := #[]
  for index in [:views.size] do
    if labels[index]! != index then continue
    let group := (List.range views.size).filter (fun j => labels[j]! == index)
    let [source] := group.filter (fun j => !receives[j]!)
      | fail "net has no unique source"
    nets := nets.push {source := views[source]!, views := group.toArray.map (fun j => views[j]!)}
  return nets

/-- Resolve a leaf through the catalogue, including port aliases. -/
def netOf (nets : Array Net) (leaf : Semantic.Concurrent.SignalLeaf) :
    Result (Fin nets.size) := do
  let some pin := (List.finRange nets.size).find? (fun pin => nets[pin].views.any (·.leaf == leaf))
    | fail "signal leaf is absent from the net catalog"
  return pin

/-- Use the resolved primitive identity, never the spelling of an overloaded call. -/
def operator (library : Semantic.Library) : Semantic.Callee → Result String
  | .primitive name => pure name
  | .declaration id => do
    let some (.callable signature) := library.bindings[id.index]?.join
      | fail "callee has no resolved signature"
    let some name := signature.primitive | fail "user function requires separate RTL lowering"
    if !signature.pure_ then fail "impure function in RTL expression"
    return name

/-- Map a primitive bitwise operation to its two-input gate. -/
def binary? : String → Option Binary
  | "and" => some .and | "nand" => some .nand | "or" => some .or | "nor" => some .nor
  | "xor" => some .xor | "xnor" => some .xnor | "=" => some .eq | "/=" => some .ne
  | _ => none

/-- Identify the closest containing entity for source diagnostics. -/
def component (checked : Semantic.Concurrent.CheckedDesign) (owner : InstanceId) :
    Result ComponentInfo := do
  let mut current := some owner
  for _ in [:checked.design.instances.size+1] do
    let some id := current | break
    let node := checked.design.instances[id.index]!
    if let .entity .. := node.kind then return (← Source.capture checked id).info
    current := node.parent
  fail "process is outside an entity instance"

/-- Flatten top-level ports by declaration and then by VHDL ordinal position. -/
def boundary (checked : Semantic.Concurrent.CheckedDesign) (nets : Array Net) :
    Result (Array (Binding nets.size) × Array (Binding nets.size)) := do
  let mut inputs := #[]
  let mut outputs := #[]
  for port in (← Source.capture checked checked.design.root).ports do
    let some object := port.source | fail "top port has no source object"
    for leaf in ← Semantic.Concurrent.objectLeaves checked.design object do
      let binding : Binding nets.size := {
        net := ← netOf nets leaf, info := (← view checked leaf).info}
      if port.mode == .in_ then inputs := inputs.push binding
      else if port.mode == .out || port.mode == .buffer then outputs := outputs.push binding
      else fail "unsupported top-level port mode"
  return (inputs, outputs)

/-- Read a composite literal in declaration and ordinal order. -/
private def scalarValues : Nat → Semantic.Value → Option (List Semantic.Value)
  | 0, _ => none
  | fuel+1, .array values | fuel+1, .record values =>
    (values.mapM (scalarValues fuel)).map List.flatten
  | _+1, value => some [value]

/-- Read the source leaf of a net in flattened subtype order. -/
def initialBit (checked : Semantic.Concurrent.CheckedDesign) (v : View) : Option Bool := do
  let object ← checked.design.objects[v.leaf.object.index]?
  let initial ← object.initial
  let leaves ← (Semantic.Concurrent.objectLeaves checked.design v.leaf.object).toOption
  let some (_,position) := leaves.zipIdx.find? (fun (leaf,_) => leaf == v.leaf) | none
  let values ← scalarValues checked.design.limits.maxDepth initial
  let value ← values[position]?
  let subtype ← Semantic.Concurrent.scalarSubtype checked.design v.leaf
  (bitValue subtype.type.template value).toOption

end LeanVHDL.CircuitIR.Netlist.Lowering
