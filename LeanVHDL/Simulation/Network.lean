/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Channels
import LeanVHDL.Simulation.History

/-!
# Signal routing and resolution

The network connects process drivers and ports to the scalar leaves of signals
and nested composites. Each update first propagates driving values out through the hierarchy,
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

/-- Bind the actual resolution declaration at each scalar leaf. The IEEE
table fold has a direct implementation. Other pure scalar resolvers use
the same bounded function evaluator as elaboration. -/
private def bindResolver (design : Concurrent.Design) (owner : InstanceId)
    (id : DeclId) (target : Concurrent.SubtypeInstance) (origin : Origin) :
    Result (List Value → Result Value) := do
  let library := design.program.behavior.library
  let .callable signature ← Behavior.binding library id
    | errorAt origin .invalidCore "resolver is not callable"
  let [formal] := signature.parameters | errorAt origin .invalidCore "invalid resolver arity"
  let domain := library.subtypes[formal.subtype.index]!.base
  let result := target.type.template
  if signature.primitive.isNone && (design.program.behavior.bodyFor? id).isNone then
    errorAt origin .unsupported "resolution function has no implementation"
  return fun sources => do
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
  -- Group child sources in the same instance order on every leaf,
  -- even when the associations list the formal fields in a different order.
  let connections := design.connections.toList.mergeSort fun a b =>
    design.objects[a.formal.object.index]!.owner.index ≤ design.objects[b.formal.object.index]!.owner.index
  for connection in connections do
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
  for connection in design.converted do
    let some last := (← Concurrent.objectLeaves design connection.actual).getLast?
      | errorAt {} .unsupported "null signal in port conversion"
    routes := routes.modify (kernel.slot last) fun route =>
      {route with outward := connection :: route.outward}
    if connection.conversion.inward.isSome then
      let some first := (← Concurrent.objectLeaves design connection.formal).head?
        | errorAt {} .unsupported "null formal in reverse port conversion"
      routes := routes.modify (kernel.slot first) fun route =>
        {route with inward := some connection}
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
    if let .association target name _ := process.code then
      let obj := design.objects[target.index]!
      let selected ← Concurrent.selectSignal design obj.owner name
      let some initial ← Concurrent.initialDefault design obj.owner selected.subtype
        | errorAt name.origin .unsupported "input association has no default value"
      let value ← Concurrent.updateSelection design target selected initial values[target.index]!
      values := values.set! target.index value
  let mut slots : Std.HashMap (Nat × List Nat) Nat := {}
  let mut offsets := #[]
  let mut routes : Array Route := #[]
  let mut signals := #[]
  for obj in design.objects, i in [:design.objects.size] do
    offsets := offsets.push routes.size
    if obj.class_ != .signal then continue
    let decl ← library.names.getDeclaration obj.declaration
    let some initial := values[i]!
      | errorAt decl.origin .unsupported "signal has no supported initial value"
    unless Concurrent.valueInSubtype library 1024 obj.subtype initial do
      errorAt decl.origin .typeMismatch "initial value violates its subtype"
    let leaves ← Concurrent.objectLeaves design ⟨i⟩
    let items ← Concurrent.flattenValue design.limits.maxDepth obj.subtype initial
    unless leaves.length == items.length do
      errorAt decl.origin .invalidCore "signal leaf count differs from initial value"
    let mut groupEnd := routes.size
    let mut group : Option (Concurrent.SubtypeInstance × Nat) := none
    let mut resolver := none
    for leaf in leaves, item in items do
      slots := slots.insert (i, leaf.path) routes.size
      if routes.size == groupEnd then
        group := none
        resolver := none
        groupEnd := routes.size + 1
        if let some (id, target, _) := Concurrent.leafResolution design leaf then
          resolver := some (← bindResolver design obj.owner id target decl.origin)
          if !target.components.isEmpty then
            let width := Concurrent.leafCount design.limits.maxDepth target
            group := some (target, width)
            groupEnd := routes.size + width
      -- Propagation visits the last leaf first and resolves the entire group there.
      let last := routes.size + 1 == groupEnd
      routes := routes.push {
        initial := item, resolve := if last then resolver else none
        group := if last then group else none}
    let path := design.instances[obj.owner.index]!.path ++ "." ++ decl.name.spelling
    let parts ← signalParts library decl.origin design.limits.maxDepth obj.subtype
    let single := parts[0]?.filter (·.positions.isEmpty)
    signals := signals.push {
      object := ⟨i⟩, name := decl.name.spelling, path
      literals := single.map (·.literals) |>.getD #[]
      vectorRange := single.bind (·.vectorRange)
      parts := if single.isSome then none else some parts
      hierarchy := hierarchy design obj.owner
      type := obj.subtype.type, initial, origin := decl.origin}
  return (← connect {design, offsets, slots, routes, maxStatements}, signals)

/-- Value carried by a connection in this cycle. An update may be active even
when it has the same value as in the previous cycle. -/
structure Update where
  /-- Resolved driving value on the outward pass, effective value on the return pass. -/
  value : Value
  /-- Whether a contributing source had a transaction in this cycle. -/
  active : Bool := false
  deriving Inhabited

/-- Reassemble one driving or effective value, evaluate the conversion once,
then distribute its result to the destination leaves in declaration order. -/
private def convertPort (kernel : Kernel) (updates : Array Update) (owner : InstanceId)
    (source target : ObjectId) (expression : Semantic.Expr) : Result (List Update) := do
  let design := kernel.design
  let domain := design.objects[source.index]!.subtype
  let result := design.objects[target.index]!.subtype
  let inputs := (← Concurrent.objectLeaves design source).map (updates[kernel.slot ·]!)
  let value ← selectionValue (some domain) (inputs.map (·.value)) expression.origin
  let term ← match expression.term with
    | .call callee [arg] => pure (Semantic.Term.call callee [{arg with term := .literal value}])
    | .convert type arg => pure (.convert type {arg with term := .literal value})
    | _ => errorAt expression.origin .invalidCore "expected a unary port conversion"
  let output ← Concurrent.evaluate design owner {expression with term}
  unless Concurrent.valueInSubtype design.program.behavior.library 1024 result output do
    errorAt expression.origin .typeMismatch "converted port value violates destination subtype"
  let active := inputs.any (·.active)
  return (← Concurrent.flattenValue design.limits.maxDepth result output).map fun v =>
    {value := v, active}

/-- Reverse the scalar distribution for a whole-composite resolver.
Driver discovery orders each leaf by process and connection binding
orders outputs by child. Each column therefore denotes one source. -/
private def resolveGroup (kernel : Kernel) (drivers : Array Value) (active : Std.TreeSet Nat)
    (updates : Array Update) (extra : Array (List Update)) (start width : Nat) (subtype : Concurrent.SubtypeInstance)
    (resolve : List Value → Result Value) : Result (Array Update) := do
  let first := kernel.routes[start]!
  let count := first.drivers.length + first.outputs.length + (extra[start]?.getD []).length
  if count == 0 then return updates
  let mut columns := Array.replicate count []
  let mut touched := false
  for i in [start:start + width] do
    let route := kernel.routes[i]!
    let converted := extra[i]?.getD []
    let sources := route.drivers.map (drivers[·]!) ++ route.outputs.map (updates[·]!.value) ++
      converted.map (·.value)
    unless sources.length == count do errorAt {} .invalidDriver "incomplete composite source"
    for source in sources, j in [:count] do
      columns := columns.modify j (source :: ·)
    touched := touched || route.drivers.any active.contains || route.outputs.any (updates[·]!.active) || converted.any (·.active)
  let inputs ← columns.toList.mapM fun values => selectionValue (some subtype) values.reverse {}
  let leaves ← Concurrent.flattenValue 1024 subtype (← resolve inputs)
  let mut result := updates
  for value in leaves, i in [start:start + width] do
    result := result.set! i {value, active := touched}
  return result

/-- Resolve all sources of each leaf together. The checked design has already
excluded multiple sources on unresolved leaves. The IEEE resolver preserves a single '-'. -/
def Kernel.propagate (kernel : Kernel) (drivers : Array Value) (active : Std.TreeSet Nat) :
    Result (Array Update) := do
  let mut updates : Array Update := kernel.routes.map fun r => {value := r.initial}
  let mut extra : Array (List Update) :=
    if kernel.design.converted.isEmpty then #[] else Array.replicate kernel.routes.size []
  let mut stop := kernel.routes.size
  for n in [:kernel.routes.size] do
    let i := kernel.routes.size - 1 - n
    if i ≥ stop then continue
    let route := kernel.routes[i]!
    for c in route.outward do
      let values ← convertPort kernel updates c.caller c.formal c.actual c.conversion.outward
      for value in values, j in [kernel.offsets[c.actual.index]!:i+1] do
        extra := extra.modify j (value :: ·)
    if let some (subtype, width) := route.group then
      let some resolve := route.resolve | errorAt {} .invalidCore "missing composite resolver"
      stop := i + 1 - width
      updates ← resolveGroup kernel drivers active updates extra stop width subtype resolve
      continue
    let converted := extra[i]?.getD []
    let sources := route.drivers.map (drivers[·]!) ++ route.outputs.map (updates[·]!.value) ++
      converted.map (·.value)
    let value ← match sources, route.resolve with
      | [], _ => pure route.initial
      | _, some resolve => resolve sources
      | [single], none => pure single
      | _, none => errorAt {} .invalidDriver "multiple sources on an unresolved signal"
    let touched := route.drivers.any active.contains || route.outputs.any (updates[·]!.active) || converted.any (·.active)
    updates := updates.set! i {value, active := touched}
  for route in kernel.routes, i in [:kernel.routes.size] do
    if let some c := route.inward then
      let some expression := c.conversion.inward | errorAt {} .invalidCore "missing inverse conversion"
      let values ← convertPort kernel updates c.caller c.actual c.formal expression
      for value in values, j in [i:kernel.routes.size] do
        updates := updates.set! j value
    if let some parent := route.input then
      updates := updates.set! i updates[parent]!
  return updates

/-- Reassemble a whole signal after the port and driver updates have settled. -/
def Kernel.effective (kernel : Kernel) (updates : Array Update) (signal : Signal) :
    Result Value := do
  let i := signal.object.index
  let start := kernel.offsets[i]!
  let stop := kernel.offsets[i+1]?.getD kernel.routes.size
  let values := (updates.extract start stop).toList.map (·.value)
  let obj := kernel.design.objects[i]!
  let value ← selectionValue (some obj.subtype) values signal.origin
  unless Concurrent.valueInSubtype kernel.design.program.behavior.library 1024 obj.subtype value do
    errorAt signal.origin .typeMismatch s!"connected value violates the subtype of {signal.path}"
  return value

end LeanVHDL.Simulation
