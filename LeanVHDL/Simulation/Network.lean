/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Basic

/-!
# Signal routing and resolution

The network connects process drivers and ports to scalar signals and vector
elements. Each update first propagates driving values out through the hierarchy,
then propagates effective values back into input and bidirectional ports.
A child output contributes one source even when it has multiple internal drivers.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value
open ResolvedCore.Semantic

/-- Recover instance boundaries from the hierarchy instead of splitting VHDL names. -/
private def hierarchy (design : Concurrent.Design) (owner : InstanceId) : Array String := Id.run do
  let mut id := owner
  let mut names := []
  for _ in [:design.instances.size] do
    let inst := design.instances[id.index]!
    let some parent := inst.parent | return (inst.path :: names).toArray
    let root := design.instances[parent.index]!.path ++ "."
    names := (inst.path.dropPrefix root).toString :: names
    id := parent
  return names.toArray

/-- Bind the actual resolution declaration once per signal. The IEEE
table fold has a direct implementation. Other pure scalar resolvers use
the same bounded function evaluator as elaboration. -/
private def bindResolver (design : Concurrent.Design) (owner : InstanceId)
    (subtype : Concurrent.SubtypeInstance) (origin : Origin) :
    Result (Option (List Value → Result Value)) := do
  let library := design.program.behavior.library
  let some indication := library.subtypes[subtype.template.index]!.resolution | return none
  let (id, target) ← match indication, subtype.components with
    | .function_ id, [] => pure (id, subtype)
    | .element (.function_ id), [element] => pure (id, element)
    | _, _ => errorAt origin .unsupported "expected scalar or element-wise resolution"
  let .callable signature ← Behavior.binding library id
    | errorAt origin .invalidCore "resolver is not callable"
  let [formal] := signature.parameters | errorAt origin .invalidCore "invalid resolver arity"
  let domain := library.subtypes[formal.subtype.index]!.base
  let result := target.type.template
  if signature.primitive.isNone && (design.program.behavior.bodyFor? id).isNone then
    errorAt origin .unsupported "resolution function has no implementation"
  return some fun sources => do
    let arg : Semantic.Expr := {
      type := domain, subtype := some formal.subtype, term := .literal (.array sources), origin }
    let value ← if let some op := signature.primitive then do
      let some value := evalOperation library op domain result [.array sources]
        | errorAt origin .invalidDriver "invalid arguments to resolution function"
      pure value
    else
      Concurrent.evaluate design owner {
        type := result, term := .call (.declaration id) [arg], origin }
    unless Concurrent.valueInSubtype library 1024 target value do
      errorAt origin .typeMismatch "resolution result violates signal subtype"
    return value

/-- Bind drivers and direct port connections. Enclosing objects precede the
corresponding instance ports, so the slot order also orders dependencies. -/
private def connect (kernel : Kernel) : Result Kernel := do
  let design := kernel.design
  let library := design.program.behavior.library
  let mut routes := kernel.routes
  for driver in design.drivers, i in [:design.drivers.size] do
    routes := routes.modify (kernel.slot driver.target) fun r => {r with drivers := i :: r.drivers}
  for connection in design.connections do
    let formal := kernel.slot connection.formal
    let actual := kernel.slot connection.actual
    let id := design.objects[connection.formal.object.index]!.declaration
    let origin := library.names.declarations[id.index]!.origin
    let .object port ← Behavior.binding library id
      | errorAt origin .invalidCore "port has no object binding"
    if actual >= formal then
      errorAt origin .invalidBinding "port actual must precede its formal in the hierarchy"
    if port.mode == .in_ || port.mode == .inout then
      routes := routes.modify formal fun r => {r with input := some actual}
    if port.mode != .in_ then
      routes := routes.modify actual fun r => {r with outputs := formal :: r.outputs}
  return {kernel with routes}

/-- Allocate one slot per scalar leaf. An implicit input assignment starts at
the anonymous signal's default before its first scheduled transaction. -/
def prepareNetwork (design : Concurrent.Design) (maxStatements : Nat) :
    Result (Kernel × Array Signal) := do
  let library := design.program.behavior.library
  for inst in design.instances do
    if let .unbound id := inst.kind then
      errorAt (← library.names.getDeclaration id).origin .unsupported "unbound component in simulation"
    if let some (_, guard) := inst.guard then
      errorAt guard.origin .unsupported "block guards require implicit guard signal updates"
  let mut values := design.objects.map (·.initial)
  for process in design.processes do
    if let .association target _ _ := process.code then
      let obj := design.objects[target.index]!
      let initial ← Concurrent.initialDefault design obj.owner obj.subtype
      values := values.set! target.index initial
  let mut offsets := #[]
  let mut routes : Array Route := #[]
  let mut signals := #[]
  for obj in design.objects, i in [:design.objects.size] do
    offsets := offsets.push routes.size
    if obj.class_ != .signal then continue
    let decl ← library.names.getDeclaration obj.declaration
    let type := obj.subtype.type.template
    unless scalar library type || type == Builtin.logicVector || type == Builtin.bitVector do
      errorAt decl.origin .unsupported "expected a scalar, bit vector or logic vector signal"
    let resolve ← bindResolver design obj.owner obj.subtype decl.origin
    let some initial := values[i]!
      | errorAt decl.origin .unsupported "signal has no supported initial value"
    unless Concurrent.valueInSubtype library 1024 obj.subtype initial do
      errorAt decl.origin .typeMismatch "initial value violates its subtype"
    let items := match initial with
      | .array elements => elements
      | value => [value]
    for item in items do routes := routes.push {initial := item, resolve}
    let element := obj.subtype.components.head?.map (·.type.template) |>.getD type
    let literals := match library.types[element.index]!.shape with
      | .enumeration entries => entries.toArray.map fun
        | .characterLiteral ch => String.singleton ch
        | literal => literal.spelling
      | _ => #[]
    let path := design.instances[obj.owner.index]!.path ++ "." ++ decl.name.spelling
    let vectorRange : Option VectorRange := do
      let bounds ← obj.subtype.indices.head?
      let left ← rank? bounds.left
      let right ← rank? bounds.right
      return {left, right, ascending := bounds.direction == .to}
    signals := signals.push {
      object := ⟨i⟩, name := decl.name.spelling, path, literals, vectorRange
      hierarchy := hierarchy design obj.owner
      type := obj.subtype.type, initial, origin := decl.origin}
  return (← connect {design, offsets, routes, maxStatements}, signals)

/-- Value carried by a connection in this cycle. An update may be active even
when it has the same value as in the previous cycle. -/
structure Update where
  /-- Resolved driving value on the outward pass, effective value on the return pass. -/
  value : Value
  /-- Whether a contributing source had a transaction in this cycle. -/
  active : Bool := false
  deriving Inhabited

/-- Resolve all sources of each leaf together. The checked design has already
excluded multiple sources on unresolved leaves. The IEEE resolver preserves a single '-'. -/
def Kernel.propagate (kernel : Kernel) (drivers : Array Value) (active : Std.TreeSet Nat) :
    Result (Array Update) := do
  let mut updates : Array Update := kernel.routes.map fun r => {value := r.initial}
  for n in [:kernel.routes.size] do
    let i := kernel.routes.size - 1 - n
    let route := kernel.routes[i]!
    let sources := route.drivers.map (drivers[·]!) ++ route.outputs.map (updates[·]!.value)
    let value ← match sources, route.resolve with
      | [], _ => pure route.initial
      | _, some resolve => resolve sources
      | [single], none => pure single
      | _, none => errorAt {} .invalidDriver "multiple sources on an unresolved signal"
    let touched := route.drivers.any active.contains || route.outputs.any (updates[·]!.active)
    updates := updates.set! i {value, active := touched}
  for route in kernel.routes, i in [:kernel.routes.size] do
    if let some parent := route.input then
      updates := updates.set! i updates[parent]!
  return updates

/-- Reassemble a whole signal after the port and driver updates have settled. -/
def Kernel.effective (kernel : Kernel) (updates : Array Update) (signal : Signal) :
    Result Value := do
  let i := signal.object.index
  let start := kernel.offsets[i]!
  let value := match signal.initial with
    | .array items => Value.array ((List.range items.length).map fun n => updates[start + n]!.value)
    | _ => updates[start]!.value
  let obj := kernel.design.objects[i]!
  unless Concurrent.valueInSubtype kernel.design.program.behavior.library 1024 obj.subtype value do
    errorAt signal.origin .typeMismatch s!"connected value violates the subtype of {signal.path}"
  return value

end LeanVHDL.Simulation
