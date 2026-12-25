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

/-- Initializers and resolvers can execute before any process starts.
Identify the evaluation by path and preserve the original source site. -/
def evaluationMessage (path : String) (notice : Concurrent.EvaluationNotice) : Result Message := do
  let text ← match notice.text with
    | some value => messageText value notice.origin
    | none => pure "Assertion violation"
  let severity ← match notice.severity with
    | some value => messageSeverity value notice.origin
    | none => pure (if notice.assertion then Severity.error else Severity.note)
  return {
    instant := {}, process := none, path, text, severity, origin := notice.origin
    kind := if notice.assertion then .assertion else .report}

/-- Bind the actual resolution declaration at each scalar leaf. The IEEE
table fold has a direct implementation. Other pure scalar resolvers use
the same bounded function evaluator as elaboration. -/
private def bindResolver (design : Concurrent.Design) (owner : InstanceId)
    (id : DeclId) (target : Concurrent.SubtypeInstance) (origin : Origin) :
    Result Resolver := do
  let library := design.program.behavior.library
  let .callable signature ← Behavior.binding library id
    | errorAt origin .invalidCore "resolver is not callable"
  let [formal] := signature.parameters | errorAt origin .invalidCore "invalid resolver arity"
  let domain := library.subtypes[formal.subtype.index]!.base
  let result := target.type.template
  if signature.primitive.isNone && (design.program.behavior.bodyFor? id).isNone then
    errorAt origin .unsupported "resolution function has no implementation"
  let path := design.instances[owner.index]!.path ++ "." ++ library.names.declarations[id.index]!.name.simpleName
  return fun sources => do
    let arg : Semantic.Expr := {
      type := domain, subtype := some formal.subtype, term := .literal (.array sources), origin }
    let (value, messages) ← if let some op := signature.primitive then do
      let some value := evalOperation library op domain result [.array sources]
        | errorAt origin .invalidDriver "invalid arguments to resolution function"
      pure (value, #[])
    else do
      let (value, notices) ← Concurrent.evaluateWithNotices design owner {
        type := result, term := .call (.declaration id) [arg], origin }
      pure (value, ← notices.mapM (evaluationMessage path))
    unless Concurrent.valueInSubtype library 1024 target value do
      errorAt origin .typeMismatch "resolution result violates signal subtype"
    return (value, messages)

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
    if ![.in_, .linkage].contains port.mode then
      routes := routes.modify actual fun r => {r with outputs := formal :: r.outputs}
  -- Each pass needs an anchor only on the receiving side. A conversion
  -- can read an empty array and still produce a nonempty result.
  for connection in design.converted do
    if let some last := connection.selection.leaves.getLast? then
      routes := routes.modify (kernel.slot last) fun route =>
        {route with outward := connection :: route.outward}
    if connection.conversion.inward.isSome then
      if let some first := (← Concurrent.objectLeaves design connection.formal).head? then
        routes := routes.modify (kernel.slot first) fun route =>
          {route with inward := some connection}
  return {kernel with routes}

/-- Implicit input assignments start at the formal's default before the
first transaction, including when only part of a port is associated. -/
private def initialValues (design : Concurrent.Design) : Result Values := do
  let mut values := design.objects.map (·.initial)
  for process in design.processes do
    if let .association target name _ := process.code then
      let obj := design.objects[target.index]!
      let selected ← Concurrent.selectSignal design obj.owner name
      let some initial ← Concurrent.initialDefault design obj.owner selected.subtype
        | errorAt name.origin .unsupported "input association has no default value"
      let value ← Concurrent.updateSelection design target selected initial values[target.index]!
      values := values.set! target.index value
  return values

/-- Add one contiguous run of scalar routes. Only the last route in a
whole-composite resolution group invokes the resolver on the outward pass. -/
private def appendRoutes (design : Concurrent.Design) (obj : Concurrent.Object)
    (leaves : List Concurrent.SignalLeaf) (initial : Value) (origin : Origin)
    (prior : Array Route) : Result (Array Route) := do
  let library := design.program.behavior.library
  let mut routes := prior
  let kind := library.signalKind obj.declaration
  let items ← Concurrent.flattenValue design.limits.maxDepth obj.subtype initial
  unless leaves.length == items.length do
    errorAt origin .invalidCore "signal leaf count differs from initial value"
  let mut groupEnd := routes.size
  let mut group : Option (Concurrent.SubtypeInstance × Nat) := none
  let mut resolver := none
  for leaf in leaves, item in items do
    if routes.size == groupEnd then
      group := none
      resolver := none
      groupEnd := routes.size + 1
      if let some (id, target, _) := Concurrent.leafResolution design leaf then
        resolver := some (← bindResolver design obj.owner id target origin)
        if !target.components.isEmpty then
          let width := Concurrent.leafCount design.limits.maxDepth target
          group := some (target, width)
          groupEnd := routes.size + width
    -- Propagation visits the last leaf first and resolves the entire group there.
    let last := routes.size + 1 == groupEnd
    routes := routes.push {
      initial := item, isRegister := kind == .register, isGuard := kind == .implicitGuard
      origin, resolve := if last then resolver else none
      group := if last then group else none}
  return routes

/-- Allocate one slot per scalar leaf and one trace channel per signal. -/
def prepareNetwork (design : Concurrent.Design) (limits : Limits) :
    Result (Kernel × Array Signal) := do
  let library := design.program.behavior.library
  let values ← initialValues design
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
    for leaf in leaves, offset in [:leaves.length] do
      slots := slots.insert (i, leaf.path) (routes.size + offset)
    routes ← appendRoutes design obj leaves initial decl.origin routes
    let path := design.instances[obj.owner.index]!.objectPath decl
    let parts ← signalParts library decl.origin design.limits.maxDepth obj.subtype
    let single := parts[0]?.filter (·.positions.isEmpty)
    signals := signals.push {
      object := ⟨i⟩, name := decl.name.spelling, path
      literals := single.map (·.literals) |>.getD #[]
      vectorRange := single.bind (·.vectorRange)
      parts := if single.isSome then none else some parts
      hierarchy := hierarchy design obj.owner
      type := obj.subtype.type, initial, origin := decl.origin}
  return (← connect {design, offsets, slots, routes, limits}, signals)

/-- Value carried by a connection in this cycle. An update may be active even
when it has the same value as in the previous cycle. -/
structure Update where
  /-- Resolved driving value on the outward pass, effective value on the return pass. -/
  value : Value
  /-- Driving value retained by a register independently of its effective value. -/
  registerValue : Option Value := none
  /-- A contributing source was active or a force or release was scheduled. -/
  active : Bool := false
  /-- Messages produced by this resolution boundary only, never by its input. -/
  messages : Array Message := #[]
  deriving Inhabited

/-- Reassemble one driving or effective value, evaluate the conversion once,
then distribute its result to the destination leaves in declaration order. -/
private def convertPort (kernel : Kernel) (updates : Array Update) (owner : InstanceId)
    (source : Concurrent.Selected) (result : Concurrent.SubtypeInstance)
    (expression : Semantic.Expr) : Result (List Update) := do
  let design := kernel.design
  let inputs := source.leaves.map (updates[kernel.slot ·]!)
  let value ← selectionValue (some source.subtype) (inputs.map (·.value)) expression.origin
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

/-- Resolution omits a fully disconnected source. A partially disconnected
source cannot supply a whole composite value (§14.7.3.2). -/
private def connectedColumns (columns : Array (List (Option Value)))
    (subtype : Concurrent.SubtypeInstance) (origin : Origin) : Result (List Value) := do
  let mut inputs := #[]
  for column in columns do
    if column.all Option.isNone then continue
    let some values := column.mapM id
      | errorAt origin .invalidDriver "partially disconnected source of a composite resolved signal"
    inputs := inputs.push (← selectionValue (some subtype) values.reverse origin)
  return inputs.toList

/-- With no physical sources the default applies. With only null drivers
a register holds its previous value and a bus resolves the empty list. -/
private def resolveScalar (route : Route) (sources : List Value) (previous : Option History) :
    Result (Value × Array Message) := do
  if sources.isEmpty then
    if route.drivers.isEmpty then return (route.initial, #[])
    if route.isRegister then
      let some old := previous | errorAt route.origin .invalidCore "missing register history"
      return (old.registerValue.getD old.current, #[])
  if let some resolve := route.resolve then return ← resolve sources
  let [single] := sources | errorAt route.origin .invalidDriver "expected one unresolved source"
  return (single, #[])

/-- Values shared by both directions of one network traversal. -/
private structure Cycle where
  /-- Current process driver transactions, including nulls. -/
  drivers : Array (Option Value)
  /-- Drivers that committed a transaction this cycle. -/
  active : Std.TreeSet Nat
  /-- Prior history for registers and implicit signals. -/
  previous : Array History
  /-- Overrides after committing this cycle's batch. -/
  forces : Forces
  /-- The batch itself distinguishes a fresh request from a held force. -/
  requests : ForceBatch

/-- A force or release is activity even when the value stays the same. -/
private def Cycle.touched (cycle : Cycle) (i : Nat) (route : Route)
    (updates : Array Update) (converted : List Update) : Bool :=
  cycle.requests.contains i || route.drivers.any cycle.active.contains ||
    route.outputs.any (updates[·]!.active) || converted.any (·.active)

/-- Driving forces bypass resolution. Ordinary driver transactions still
commit, so a release can use their latest values. -/
private def driveScalar (cycle : Cycle) (i : Nat) (route : Route) (updates : Array Update)
    (converted : List Update) : Result Update := do
  let active := cycle.touched i route updates converted
  if route.isGuard then
    return {value := (cycle.previous[i]?.map (·.current)).getD route.initial, active}
  if let some value := cycle.forces.driving[i]? then return {value, active}
  let sources := route.drivers.filterMap (cycle.drivers[·]!) ++
    route.outputs.map (updates[·]!.value) ++ converted.map (·.value)
  let (value, messages) ← resolveScalar route sources cycle.previous[i]?
  return {value, active, messages}

/-- Reverse scalar distribution for one whole-composite resolver. Each
column corresponds to one process or port in the same order on every leaf. -/
private def groupValues (kernel : Kernel) (cycle : Cycle) (updates : Array Update)
    (extra : Array (List Update)) (start width : Nat) (subtype : Concurrent.SubtypeInstance)
    (resolve : Resolver) : Result (List Value × Array Message) := do
  let first := kernel.routes[start]!
  if cycle.forces.driving.contains start then
    let values ← (List.range width).mapM fun offset => do
      let some value := cycle.forces.driving[start + offset]?
        | errorAt first.origin .invalidCore "incomplete composite force"
      return value
    return (values, #[])
  let count := first.drivers.length + first.outputs.length + (extra[start]?.getD []).length
  if count == 0 then return ((kernel.routes.extract start (start + width)).toList.map (·.initial), #[])
  let mut columns := Array.replicate count []
  for i in [start:start + width] do
    let route := kernel.routes[i]!
    let sources := route.drivers.map (cycle.drivers[·]!) ++ route.outputs.map (some updates[·]!.value) ++
      (extra[i]?.getD []).map (some ·.value)
    unless sources.length == count do errorAt {} .invalidDriver "incomplete composite source"
    for source in sources, j in [:count] do
      columns := columns.modify j (source :: ·)
  let inputs ← connectedColumns columns subtype first.origin
  if inputs.isEmpty && first.isRegister then
    let values := (cycle.previous.extract start (start + width)).toList.map fun h => h.registerValue.getD h.current
    return (values, #[])
  let (result, messages) ← resolve inputs
  return (← Concurrent.flattenValue 1024 subtype result, messages)

/-- Pass driving values from each child towards its parent before applying
effective forces. All members of one resolved composite share activity. -/
private def drive (kernel : Kernel) (cycle : Cycle) : Result (Array Update) := do
  let mut updates : Array Update := kernel.routes.map fun r => {value := r.initial}
  let mut extra : Array (List Update) :=
    if kernel.design.converted.isEmpty then #[] else Array.replicate kernel.routes.size []
  let mut stop := kernel.routes.size
  for n in [:kernel.routes.size] do
    let i := kernel.routes.size - 1 - n
    if i ≥ stop then continue
    let route := kernel.routes[i]!
    for c in route.outward do
      let formal : Concurrent.Selected := {
        subtype := kernel.design.objects[c.formal.index]!.subtype
        leaves := ← Concurrent.objectLeaves kernel.design c.formal}
      let values ← convertPort kernel updates c.caller formal c.selection.subtype c.conversion.outward
      unless values.length == c.selection.leaves.length do
        errorAt c.conversion.outward.origin .invalidCore "converted output length mismatch"
      for value in values, leaf in c.selection.leaves do
        extra := extra.modify (kernel.slot leaf) (value :: ·)
    if let some (subtype, width) := route.group then
      let some resolve := route.resolve | errorAt {} .invalidCore "missing composite resolver"
      stop := i + 1 - width
      let (values, messages) ← groupValues kernel cycle updates extra stop width subtype resolve
      let mut active := false
      for j in [stop:i+1] do
        active := active || cycle.touched j kernel.routes[j]! updates (extra[j]?.getD [])
      for value in values, j in [stop:i+1] do
        updates := updates.set! j {value, active, messages := if j == i then messages else #[]}
    else
      updates := updates.set! i (← driveScalar cycle i route updates (extra[i]?.getD []))
  return updates

/-- Resolve driving values outward, then distribute effective values inward.
A forced input affects its own subtree without changing the enclosing actual. -/
def Kernel.propagate (kernel : Kernel) (drivers : Array (Option Value)) (active : Std.TreeSet Nat)
    (previous : Array History := #[]) (forces : Forces := {}) (requests : ForceBatch := {}) :
    Result (Array Update) := do
  let mut updates ← drive kernel {drivers, active, previous, forces, requests}
  for route in kernel.routes, i in [:kernel.routes.size] do
    if let some c := route.inward then
      let some expression := c.conversion.inward | errorAt {} .invalidCore "missing inverse conversion"
      let formal := kernel.design.objects[c.formal.index]!.subtype
      let values ← convertPort kernel updates c.caller c.selection formal expression
      let leaves ← Concurrent.objectLeaves kernel.design c.formal
      unless values.length == leaves.length do
        errorAt expression.origin .invalidCore "converted input length mismatch"
      for value in values, leaf in leaves do
        updates := updates.set! (kernel.slot leaf) value
    let current := updates[i]!
    let source := (route.input.map (updates[·]!)).getD current
    let value := if route.isGuard then source.value else forces.effective.getD i source.value
    let touched := source.active || current.active || requests.contains i
    updates := updates.set! i {
      value, active := touched, messages := current.messages
      registerValue := if route.isRegister then some current.value else none}
  return updates

/-- Reassemble a whole signal after the port and driver updates have settled. -/
def Kernel.effective (kernel : Kernel) (history : Array History) (signal : Signal) :
    Result Value := do
  let i := signal.object.index
  let start := kernel.offsets[i]!
  let stop := kernel.offsets[i+1]?.getD kernel.routes.size
  let values := (history.extract start stop).toList.map (·.current)
  let obj := kernel.design.objects[i]!
  let value ← selectionValue (some obj.subtype) values signal.origin
  unless Concurrent.valueInSubtype kernel.design.program.behavior.library 1024 obj.subtype value do
    errorAt signal.origin .typeMismatch s!"connected value violates the subtype of {signal.path}"
  return value

end LeanVHDL.Simulation
