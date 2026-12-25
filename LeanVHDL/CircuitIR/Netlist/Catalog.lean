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

/-- Return the number of literal positions of a user enumeration. -/
def states (lib : Semantic.Library) (type : TypeId) : Option Nat := do
  guard (!scalarType type)
  let .enumeration literals := (← lib.types[type.index]?).shape | none
  guard (!literals.isEmpty)
  return literals.length

/-- The compiler's INTEGER model uses signed 32-bit arithmetic. -/
def integerType (type : TypeId) : Bool :=
  type == Semantic.Builtin.integer || type == Semantic.Builtin.universalInteger

/-- A scalar occupies one wire unless the design selects an enumeration encoding. -/
def bitWidth (lib : Semantic.Library) (encoding : StateEncoding) (type : TypeId) : Nat :=
  if integerType type then 32 else match states lib type with
  | none => 1
  | some count => if encoding == .oneHot then count else (count - 1).log2 + 1

/-- Physical slot count, including enumerated array elements and record fields. -/
def encodedSize (lib : Semantic.Library) (encoding : StateEncoding) :
    Nat → Semantic.Concurrent.SubtypeInstance → Nat
  | 0, _ => 0
  | fuel+1, s =>
    if s.components.isEmpty then bitWidth lib encoding s.type.template
    else (s.indices.foldl (fun w b => w * b.length.getD 0) 1) *
      (s.components.map (encodedSize lib encoding fuel)).sum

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

/-- Use one encoding for initial values, literals, case choices and writes. -/
def encodeValue (lib : Semantic.Library) (encoding : StateEncoding) (type : TypeId)
    (value : Semantic.Value) (origin : Origin := {}) : Result (List Bool) := do
  if integerType type then
    let .number x := value | fail "expected an integer" origin
    unless x.den == 1 && -2147483648 ≤ x.num && x.num ≤ 2147483647 do
      fail "integer exceeds the synthesis range" origin
    let raw := (x.num % 4294967296).toNat
    return (List.range 32).reverse.map raw.testBit
  let some count := states lib type | return [← bitValue type value origin]
  let .enumeration pos := value | fail "expected an enumeration literal" origin
  if pos >= count then fail "invalid enumeration position" origin
  let width := bitWidth lib encoding type
  return (List.range width).map fun i =>
    if encoding == .oneHot then i == pos else pos.testBit (width - 1 - i)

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
  let type := selected.type.template
  if !scalarType type && !integerType type && (states library type).isNone then
    fail "unsupported scalar hardware type" declaration.origin
  if scalarType selected.type.template && !fullBooleanDomain library selected then
    fail "constrained scalar signal excludes a Boolean value" declaration.origin
  if declaration.kind == .port && binding.mode == .inout && object.owner == design.root then
    fail "top-level bidirectional ports require an external driver model" declaration.origin
  let some owner := design.instances[object.owner.index]? | fail "missing signal owner"
  let suffix := leaf.path.foldl (fun s index => s ++ s!"[ordinal:{index}]") ""
  let typeName := (library.types[selected.type.template.index]?).map (·.name) |>.getD ""
  return {leaf, info := {
    name := declaration.name.spelling, typeName, mode := binding.mode,
    path := owner.objectPath declaration ++ suffix,
    origin := declaration.origin, source := some leaf.object, selection := leaf.path,
    subtype := some object.subtype }}

/-- Distinguish the wire names of a multi-bit source scalar. -/
private def positionView (width lane : Nat) (v : View) : View :=
  if width == 1 then v else
  {v with lane, info := {v.info with
    path := v.info.path ++ s!"[bit:{lane}]"
    selection := v.info.selection ++ [lane]}}

private abbrev LeafSet := Std.HashSet (Nat × List Nat)

/-- Follow the effective value through direct inputs and nested INOUTs.
An OUT or BUFFER driving the port still reads its own local value. -/
private def returnLeaves (d : Semantic.Concurrent.Design) : LeafSet := Id.run do
  let mut leaves : LeafSet := {}
  for c in d.converted do
    if c.conversion.inward.isNone || c.conversion.outward.isNone then continue
    for leaf in c.formalView.leaves do leaves := leaves.insert (leaf.object.index, leaf.path)
  if leaves.isEmpty then return leaves
  let lib := d.program.behavior.library
  for _ in [:d.connections.size] do
    let before := leaves.size
    for c in d.connections do
      unless leaves.contains (c.actual.object.index, c.actual.path) do continue
      let obj := d.objects[c.formal.object.index]!
      let some (.object port) := lib.bindings[obj.declaration.index]?.join | continue
      if [.in_, .inout].contains port.mode then
        leaves := leaves.insert (c.formal.object.index, c.formal.path)
    if before == leaves.size then break
  return leaves

/-- Keep each existing alias group intact on the drive side. Append one
return wire per affected lane, shared by every reader of that value. -/
private def splitReturns (d : Semantic.Concurrent.Design) (nets : Array Net) :
    Result (Array Net) := do
  let leaves := returnLeaves d
  if leaves.isEmpty then return nets
  let split := fun (v : View) => leaves.contains (v.leaf.object.index, v.leaf.path)
  let drive := fun (v : View) => if split v then
      {v with role := .driving, info := {v.info with path := v.info.path ++ "$driving"}}
    else v
  let mut result := nets
  for net in nets, i in [:nets.size] do
    let readers := (net.views.filter split).map fun v => {v with role := .effective}
    let some source := readers[0]? | continue
    if result.size >= d.limits.maxLeaves then fail "return wires exceed design limit" source.info.origin
    result := result.set! i {source := drive net.source, views := net.views.map drive}
    result := result.push {source, views := readers}
  return result

/-- Connections form wire equivalence classes, including nested port maps.
All spellings and source leaves remain as views of the same net. -/
def catalog (checked : Semantic.Concurrent.CheckedDesign) (encoding := StateEncoding.binary) : Result (Array Net) := do
  let design := checked.design
  let mut views : Array View := #[]
  for index in [:design.objects.size] do
    let obj := design.objects[index]!
    if obj.class_ != .signal && obj.class_ != .variable then continue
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
    let some s := Semantic.Concurrent.scalarSubtype design views[source]!.leaf
      | fail "missing source subtype"
    let width := bitWidth design.program.behavior.library encoding s.type.template
    if nets.size + width > design.limits.maxLeaves then fail "encoded net count exceeds design limit"
    for lane in [:width] do
      let project := positionView width lane
      nets := nets.push {
        source := project views[source]!, views := group.toArray.map (fun j => project views[j]!)}
  splitReturns design nets

/-- Resolve a leaf through the catalogue, including port aliases. -/
def netOf (nets : Array Net) (leaf : Semantic.Concurrent.SignalLeaf)
    (read := false) : Result (Fin nets.size) := do
  let some pin := (List.finRange nets.size).find? (fun pin =>
      nets[pin].views.any (fun v => v.leaf == leaf && v.role.accepts read))
    | fail "signal leaf is absent from the net catalog"
  return pin

/-- All lanes of a scalar, including the particular alias used to read or write it. -/
def lanes (nets : Array Net) (leaf : Semantic.Concurrent.SignalLeaf)
    (read := false) : Result (List (Fin nets.size × PortInfo)) := do
  let first ← netOf nets leaf read
  let mut result := []
  for i in [first.val:nets.size] do
    if h : i < nets.size then
      let some v := nets[i].views.find? (fun v => v.leaf == leaf && v.role.accepts read) | break
      result := (⟨i,h⟩,v.info) :: result
  return result.reverse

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
      for (pin,info) in ← lanes nets leaf do
        let binding : Binding nets.size := {net := pin, info}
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
def initialBit (checked : Semantic.Concurrent.CheckedDesign) (v : View)
    (encoding := StateEncoding.binary) : Option Bool := do
  let object ← checked.design.objects[v.leaf.object.index]?
  let initial ← object.initial
  let leaves ← (Semantic.Concurrent.objectLeaves checked.design v.leaf.object).toOption
  let some (_,position) := leaves.zipIdx.find? (fun (leaf,_) => leaf == v.leaf) | none
  let values ← scalarValues checked.design.limits.maxDepth initial
  let value ← values[position]?
  let subtype ← Semantic.Concurrent.scalarSubtype checked.design v.leaf
  let bits ← (encodeValue checked.design.program.behavior.library encoding subtype.type.template value).toOption
  bits[v.lane]?

end LeanVHDL.CircuitIR.Netlist.Lowering
