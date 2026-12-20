/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.CircuitIR.Netlist.Model
import LeanVHDL.ResolvedCore.Semantic.Concurrent

/-!
# Extracting a Boolean netlist from VHDL

The extractor turns a checked hierarchy into a feed-forward network of two-state Boolean
gates. It groups connected signal leaves into nets, finds each net's source and translates
supported process bodies into formulas.

The extractor orders gates by their dependencies and reports constructs outside this subset,
including state and multiple drivers. It preserves source delay annotations for inspection.
-/

namespace LeanVHDL.CircuitIR.Netlist
open ResolvedCore

private def fail (message : String) (origin : Origin := {}) : Result α :=
  .error [{code := .unsupported, message := "RTL generator: " ++ message, origin}]

private def scalarType (type : TypeId) : Bool :=
  [Semantic.Builtin.boolean, Semantic.Builtin.bit, Semantic.Builtin.logic].contains type

private def fullBooleanDomain (library : Semantic.Library)
    (subtype : Semantic.Concurrent.SubtypeInstance) : Bool :=
  let firstBit := if subtype.type.template == Semantic.Builtin.logic then 2 else 0
  Semantic.Concurrent.valueInSubtype library 1024 subtype (.enumeration firstBit) &&
    Semantic.Concurrent.valueInSubtype library 1024 subtype (.enumeration (firstBit+1))

private def bitValue (type : TypeId) (value : Semantic.Value) (origin : Origin := {}) :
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

private def view (checked : Semantic.Concurrent.CheckedDesign)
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
    path := owner.path ++ "." ++ declaration.name.spelling ++ suffix,
    origin := declaration.origin, source := some leaf.object, selection := leaf.path,
    subtype := some object.subtype }}

/-- Connections form wire equivalence classes, including nested port maps.
All spellings and source leaves remain as views of the same net. -/
private def catalog (checked : Semantic.Concurrent.CheckedDesign) : Result (Array Net) := do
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

private def netOf (nets : Array Net) (leaf : Semantic.Concurrent.SignalLeaf) :
    Result (Fin nets.size) := do
  let some pin := (List.finRange nets.size).find? (fun pin => nets[pin].views.any (·.leaf == leaf))
    | fail "signal leaf is absent from the net catalog"
  return pin

private def operator (library : Semantic.Library) : Semantic.Callee → Result String
  | .primitive name => pure name
  | .declaration id => do
    let some (.callable signature) := library.bindings[id.index]?.join
      | fail "callee has no resolved signature"
    let some name := signature.primitive | fail "user function requires separate RTL lowering"
    if !signature.pure_ then fail "impure function in RTL expression"
    return name

private def binary? : String → Option Binary
  | "and" => some .and | "nand" => some .nand | "or" => some .or | "nor" => some .nor
  | "xor" => some .xor | "xnor" => some .xnor | "=" => some .eq | "/=" => some .ne
  | _ => none

private def staticScalar (design : Semantic.Concurrent.Design) (owner : InstanceId)
    : Nat → Semantic.Expr → Bool
  | 0, _ => false
  | fuel+1, value => value.staticness != .dynamic && match value.term with
    | .literal _ => true
    | .reference declaration =>
      (Semantic.Concurrent.findObject design owner declaration).any (fun id =>
        (design.objects[id.index]?).any (fun object =>
          [.constant, .generic_, .loopParameter].contains object.class_))
    | .checkSubtype sid inner | .qualify sid inner =>
      staticScalar design owner fuel inner &&
        (Semantic.Concurrent.specialize design owner sid).toOption.any (fun subtype =>
          (Semantic.Concurrent.evaluate design owner inner).toOption.any
            (Semantic.Concurrent.valueInSubtype design.program.behavior.library 1024 subtype))
    | _ => false

private def expression (checked : Semantic.Concurrent.CheckedDesign) (nets : Array Net) :
    Nat → InstanceId → Semantic.Expr → Result (Formula nets.size)
  | 0, _, value => fail "expression depth exceeded" value.origin
  | fuel+1, owner, value => do
    let design := checked.design
    if !scalarType value.type then
      fail "expression is outside the scalar Boolean subset" value.origin
    match value.term with
    | .literal literal => return .constant (← bitValue value.type literal value.origin)
    | .checkSubtype sid e | .qualify sid e =>
      let subtype ← Semantic.Concurrent.specialize design owner sid
      if !fullBooleanDomain design.program.behavior.library subtype then
        fail "subtype check excludes a Boolean value" value.origin
      expression checked nets fuel owner e
    | .call callee arguments =>
      let op ← operator design.program.behavior.library callee
      match op, arguments with
      | "not", [a] => return .not (← expression checked nets fuel owner a)
      | _, [a,b] =>
        if (op == "=" || op == "/=") && staticScalar design owner fuel a &&
            staticScalar design owner fuel b && (!scalarType a.type || !scalarType b.type) then
          let literal ← Semantic.Concurrent.evaluate design owner value
          return .constant (← bitValue value.type literal value.origin)
        let some op := binary? op | fail "unsupported Boolean operator" value.origin
        return .binary op (← expression checked nets fuel owner a)
          (← expression checked nets fuel owner b)
      | _, _ => fail "unsupported Boolean call or arity" value.origin
    | .reference _ | .index .. | .field .. | .slice .. =>
      match Semantic.Concurrent.selectSignal design owner value with
      | .ok selected =>
        let [leaf] := selected.leaves | fail "expression selects several scalar leaves" value.origin
        return .read (← netOf nets leaf) (← view checked leaf).info
      | .error _ =>
        if value.staticness == .dynamic then
          fail "dynamic selection or non-signal reference" value.origin
        let literal ← Semantic.Concurrent.evaluate design owner value
        return .constant (← bitValue value.type literal value.origin)
    | _ => fail "unsupported expression form" value.origin

private def safeCondition (library : Semantic.Library) : Nat → Semantic.Expr → Result Unit
  | 0, e => fail "condition depth exceeded" e.origin
  | fuel+1, e => do
    match e.term with
    | .literal _ | .reference _ => pure ()
    | .checkSubtype _ x | .qualify _ x => safeCondition library fuel x
    | .call callee args =>
      let name ← operator library callee
      if name != "not" && (binary? name).isNone &&
          name != "rising_edge" && name != "falling_edge" then
        fail "unsupported or effectful condition" e.origin
      for arg in args do safeCondition library fuel arg
    | _ => fail "unsupported condition form" e.origin

private structure Transfer (n : Nat) where
  target : Fin n
  output : PortInfo
  value : Formula n
  assignments : List Assignment

private def statement (checked : Semantic.Concurrent.CheckedDesign) (nets : Array Net) :
    Nat → InstanceId → List Semantic.Behavior.Statement → Result (Transfer nets.size)
  | 0, _, _ => fail "statement depth exceeded"
  | fuel+1, owner, [s] => do
    let design := checked.design
    match s.node with
    | .assignSignal target mode (.transactions [transaction]) =>
      let some value := transaction.value | fail "disconnection waveform" s.origin
      let selected ← Semantic.Concurrent.selectSignal design owner target
      let [leaf] := selected.leaves | fail "assignment has several scalar targets" s.origin
      let delayFs ← match transaction.after with
        | none => pure 0
        | some after => do
          if after.staticness == .dynamic then fail "dynamic assignment delay" after.origin
          let .number delay ← Semantic.Concurrent.evaluate design owner after
            | fail "delay is not physical time" after.origin
          if delay < 0 then fail "negative assignment delay" after.origin
          pure delay
      return {
        target := ← netOf nets leaf, output := (← view checked leaf).info,
        value := ← expression checked nets design.limits.maxDepth owner value,
        assignments := [{target, mode, transaction, delayFs}] }
    | .branch condition yes no =>
      safeCondition design.program.behavior.library design.limits.maxDepth condition
      let a ← statement checked nets fuel owner yes
      let b ← statement checked nets fuel owner no
      if a.target != b.target then fail "branches assign different targets" s.origin
      let value ← if a.value == b.value then pure a.value else do
        let condition ← expression checked nets design.limits.maxDepth owner condition
        pure (.choose condition a.value b.value)
      return {a with value, assignments := a.assignments ++ b.assignments}
    | _ => fail "stateful, incomplete, effectful or unsupported process body" s.origin
  | _, _, _ => fail "process must have one total signal assignment or total conditional tree"

private def component (checked : Semantic.Concurrent.CheckedDesign) (owner : InstanceId) :
    Result ComponentInfo := do
  let mut current := some owner
  for _ in [:checked.design.instances.size+1] do
    let some id := current | break
    let node := checked.design.instances[id.index]!
    if let .entity .. := node.kind then return (← Source.capture checked id).info
    current := node.parent
  fail "process is outside an entity instance"

private def lowerProcess (checked : Semantic.Concurrent.CheckedDesign)
    (nets : Array Net) (index : Nat)
    (process : Semantic.Concurrent.Process) : Result (Gate nets.size) := do
  let design := checked.design
  if process.postponed then fail "postponed process"
  let transfer : Transfer nets.size ← match process.code with
    | .equivalent s guard => do
      if guard.isSome then fail "guarded assignment" s.origin
      statement checked nets design.limits.maxDepth process.owner [s]
    | .body scope => do
      let some body := design.program.behavior.bodies.find? (·.scope == scope)
        | fail "missing process body"
      statement checked nets design.limits.maxDepth process.owner body.statements
    | .association _ selection actual => do
      let selected ← Semantic.Concurrent.selectSignal design process.owner selection
      let [leaf] := selected.leaves | fail "composite implicit association"
      let target ← netOf nets leaf
      let output := (← view checked leaf).info
      let value ← expression checked nets design.limits.maxDepth actual.owner actual.expression
      pure {target, output, value, assignments := []}
  let sensitivity ← match process.sensitivity with
    | .all => pure transfer.value.dependencies
    | .explicit signals => do
      let scope := match process.code with
        | .association _ _ actual => actual.owner
        | _ => process.owner
      let leaves ← signals.flatMapM (fun e => do
        return (← Semantic.Concurrent.selectSignal design scope e).leaves)
      leaves.mapM (netOf nets)
    | .absent => fail "process without a combinational sensitivity list"
  if !transfer.value.dependencies.all sensitivity.contains then
    fail "incomplete sensitivity list"
  let info ← component checked process.owner
  return {
    process := ⟨index⟩, original := process, info,
    target := transfer.target, output := transfer.output, expression := transfer.value,
    assignments := transfer.assignments}

private def boundary (checked : Semantic.Concurrent.CheckedDesign) (nets : Array Net) :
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

private def scalarValues : Nat → Semantic.Value → Option (List Semantic.Value)
  | 0, _ => none
  | fuel+1, .array values | fuel+1, .record values =>
    (values.mapM (scalarValues fuel)).map List.flatten
  | _+1, value => some [value]

/-- Read the source leaf of an undriven net in flattened subtype order. -/
private def seedValue (checked : Semantic.Concurrent.CheckedDesign) (net : Net) : Option Bool := do
  let v := net.source
  let object ← checked.design.objects[v.leaf.object.index]?
  let initial ← object.initial
  let leaves ← (Semantic.Concurrent.objectLeaves checked.design v.leaf.object).toOption
  let some (_,position) := leaves.zipIdx.find? (fun (leaf,_) => leaf == v.leaf) | none
  let values ← scalarValues checked.design.limits.maxDepth initial
  let value ← values[position]?
  let subtype ← Semantic.Concurrent.scalarSubtype checked.design v.leaf
  (bitValue subtype.type.template value).toOption

/-- Topologically order every extracted process; never prune unsupported or
unconnected behavior to make a design pass. Connection and scheduling facts are
checked independently before a result is returned. -/
def generate (checked : Semantic.Concurrent.CheckedDesign) : Result Checked := do
  for node in checked.design.instances do
    if let .unbound .. := node.kind then fail "unbound component"
  for object in checked.design.objects do
    if ![.signal, .constant, .generic_, .loopParameter].contains object.class_ then
      fail "stateful object requires separate RTL lowering"
  let nets ← catalog checked
  let (inputs, outputs) ← boundary checked nets
  let mut pending : List (Gate nets.size) := []
  for (process,index) in checked.design.processes.toList.zipIdx do
    pending := pending ++ [← lowerProcess checked nets index process]
  let targets := pending.map (·.target)
  if targets.eraseDups.length != targets.length then fail "multiple drivers need a resolution model"
  if inputs.any (fun input => targets.contains input.net) then fail "internally driven input port"
  let mut seeds := []
  for pin in List.finRange nets.size do
    if inputs.any (·.net == pin) || targets.contains pin then continue
    if let some value := seedValue checked nets[pin] then seeds := seeds ++ [(pin,value)]
  let mut ready := inputs.toList.map (·.net) ++ seeds.map Prod.fst
  let mut gates := []
  for _ in [:pending.length] do
    let some next := pending.find? (fun g => g.expression.dependencies.all ready.contains)
      | fail "cycle, undriven signal or state dependency"
    pending := pending.filter (·.process != next.process)
    ready := next.target :: ready
    gates := gates ++ [next]
  let info := (← Source.capture checked checked.design.root).info
  let program : Program := {source := checked, info, nets, inputs, outputs, seeds, gates}
  if valid : validate program = true then
    if links : program.LinksSound then
      if ordered : FutureSafe program.gates then
        if inputs : program.InputLookup then
          if readOnly : program.InputsReadOnly then
            return ⟨program, valid, links, ordered, inputs, readOnly⟩
          else fail "input is driven by a process"
        else fail "ambiguous input aliases"
      else fail "internal topological-order check failed"
    else fail "internal port-connection check failed"
  else fail "undriven output or invalid dataflow schedule"

def compileFiles (files : List SourceFile) (top : Semantic.Concurrent.Top)
    (limits : Semantic.Concurrent.Limits := {}) : Result Checked := do
  generate (← Semantic.Concurrent.elaborateFiles files top limits)

end LeanVHDL.CircuitIR.Netlist
