/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.Simulation.Execute

/-!
# Scheduling signal updates and process timeouts

The scheduler runs every process once at initialization. Each later cycle commits
the transactions due at the earliest scheduled time together, records changes
and resumes each process awakened by a timeout or event once. A zero delay
keeps physical time fixed and advances the delta index.

Direct scalar port connections propagate in the same update phase. An expression
connected to an input port has its own implicit assignment process.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value
open ResolvedCore.Semantic

/-- Determine which object supplies each connected port or signal. A direct
input reads its actual, while a driving output supplies the actual's value. -/
private def sources (design : Concurrent.Design) : Result (Array (Option ObjectId)) := do
  let library := design.program.behavior.library
  let mut links := Array.replicate design.objects.size none
  for connection in design.connections do
    let formal := connection.formal.object
    let actual := connection.actual.object
    let id := design.objects[formal.index]!.declaration
    let origin := library.names.declarations[id.index]!.origin
    let .object port ← Behavior.binding library id
      | errorAt origin .invalidCore "port has no object binding"
    let (sink, source) ← match port.mode with
      | .in_ => pure (formal, actual)
      | .out | .buffer => pure (actual, formal)
      | .inout => errorAt origin .unsupported "bidirectional port simulation is pending"
    if links[sink.index]!.isSome then
      errorAt origin .invalidDriver "multiple port sources for one scalar signal"
    links := links.set! sink.index (some source)
  return links

/-- Follow the direction of signal flow to the source of a connected scalar net. -/
private def rootOf (links : Array (Option ObjectId)) (oid : ObjectId) (origin : Origin) :
    Result ObjectId := do
  let mut current := oid
  for _ in [:links.size] do
    let some parent := links[current.index]! | return current
    current := parent
  errorAt origin .invalidBinding "cycle in scalar port connections"

/-- The initial effective values and fanout of the scalar nets. -/
private structure Network where
  /-- Signal locations and initial observations in object order. -/
  signals : Array Signal
  /-- Effective values after propagating the initial port values. -/
  values : Values
  /-- All objects supplied by each source, including the source itself. -/
  fanout : Array (List ObjectId)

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

/-- Give implicit input assignments their anonymous signal's default before
the first delta, then propagate initial values through direct connections. -/
private def network (design : Concurrent.Design) : Result Network := do
  let library := design.program.behavior.library
  let links ← sources design
  let mut values := design.objects.map (·.initial)
  for process in design.processes do
    if let .association target _ _ := process.code then
      let obj := design.objects[target.index]!
      let initial ← Concurrent.initialDefault design obj.owner obj.subtype
      values := values.set! target.index initial
  let mut signals := #[]
  let mut fanout := Array.replicate design.objects.size []
  for i in [:design.objects.size] do
    let obj := design.objects[i]!
    if obj.class_ != .signal then continue
    let decl ← library.names.getDeclaration obj.declaration
    unless scalar library obj.subtype.type.template do
      errorAt decl.origin .unsupported "simulation currently requires scalar signals"
    if obj.subtype.resolved then
      errorAt decl.origin .unsupported "resolved signal simulation is pending"
    let oid : ObjectId := ⟨i⟩
    let root ← rootOf links oid decl.origin
    let some initial := values[root.index]!
      | errorAt decl.origin .unsupported "signal has no supported initial value"
    unless Concurrent.valueInSubtype library 1024 obj.subtype initial do
      errorAt decl.origin .typeMismatch "initial port value violates its subtype"
    let path := design.instances[obj.owner.index]!.path ++ "." ++ decl.name.spelling
    let literals := match library.types[obj.subtype.type.template.index]!.shape with
      | .enumeration items => items.toArray.map fun
        | .characterLiteral ch => String.singleton ch
        | literal => literal.spelling
      | _ => #[]
    signals := signals.push {
      object := oid, name := decl.name.spelling, path, literals
      hierarchy := hierarchy design obj.owner
      type := obj.subtype.type, initial, origin := decl.origin}
    values := values.set! i (some initial)
    fanout := fanout.modify root.index (oid :: ·)
  return {signals, values, fanout := fanout.map List.reverse}

/-- Validate static routing before the first process runs. -/
private def prepare (design : Concurrent.Design) (net : Network) (maxStatements : Nat) :
    Result Kernel := do
  let library := design.program.behavior.library
  for inst in design.instances do
    if let .unbound id := inst.kind then
      errorAt (← library.names.getDeclaration id).origin .unsupported "unbound component in simulation"
    if let some (_, guard) := inst.guard then
      errorAt guard.origin .unsupported "block guards require implicit guard signal updates"
  let mut targets := #[]
  let mut driven : Std.TreeSet Nat := {}
  for driver in design.drivers do
    let i := driver.target.object.index
    if driven.contains i || net.fanout[i]!.isEmpty then
      let id := design.objects[i]!.declaration
      errorAt (← library.names.getDeclaration id).origin .invalidDriver "multiple scalar sources"
    driven := driven.insert i
    targets := targets.push net.fanout[i]!
  return {design, targets, maxStatements}

/-- The earliest transaction or timeout. Equal times form a single batch. -/
def State.nextTime? (state : State) : Option Nat := Id.run do
  let mut next : Option Nat := none
  for (_, queue) in state.pending do
    if let some tx := queue.head? then
      next := some (min tx.timeFs (next.getD tx.timeFs))
  for process in state.processes do
    if let some time := process.wakeAt then
      next := some (min time (next.getD time))
  return next

/-- True when no driver transaction or process timeout can advance the simulation. -/
def State.quiescent (state : State) : Bool :=
  state.nextTime?.isNone

/-- Activate each runnable process once against the same effective signal values.
A process awakened by a signal discards any timeout from its previous wait. -/
private def activate (state : State) (changed : Std.TreeSet Nat) (initial := false) :
    Result State := do
  let now := state.trace.timeFs
  let mut pending := state.pending
  let mut processes := state.processes
  for process in state.processes, i in [:state.processes.size] do
    unless initial || process.wakeAt == some now ||
        process.sensitivity.any (fun oid => changed.contains oid.index) do continue
    let (suspended, updates) ← process.resume now state.values pending state.kernel.maxStatements
    processes := processes.set! i suspended
    pending := updates
  let result := {state with processes, pending}
  let completion := if result.quiescent then Completion.quiescent else .active
  return {result with trace := {result.trace with completion}}

/-- Initialize drivers and execute all processes once. Scheduled transactions
take effect only in subsequent updates, including those due at time zero. -/
def start (checked : Concurrent.CheckedDesign) (limits : Limits := {}) : Result State := do
  let design := checked.design
  let net ← network design
  let kernel ← prepare design net limits.maxStatements
  let processes ← (Array.range design.processes.size).mapM fun i => prepareProcess design ⟨i⟩
  let drivers ← design.drivers.mapM fun driver => do
    let some initial := net.values[driver.target.object.index]!
      | errorAt {} .invalidDriver "uninitialized driver"
    return initial
  let trace : Trace := {signals := net.signals}
  activate {kernel, drivers, processes, pending := {}, values := net.values, trace} {} true

/-- Commit one batch and run every process awakened by changes or timeouts.
A new physical time starts at delta zero. A quiescent state stays unchanged. -/
def step (state : State) : Result State := do
  let some timeFs := state.nextTime? | return state
  let delta := if timeFs == state.trace.timeFs then state.trace.lastDelta + 1 else 0
  let design := state.kernel.design
  let library := design.program.behavior.library
  let mut values := state.values
  let mut drivers := state.drivers
  let mut events := state.trace.events
  let mut pending := state.pending
  let mut changed : Std.TreeSet Nat := {}
  for (index, queue) in state.pending do
    let tx :: later := queue | errorAt {} .invalidCore "empty driver queue"
    if tx.timeFs != timeFs then continue
    pending := if later.isEmpty then pending.erase index else pending.insert index later
    let some targets := state.kernel.targets[index]?
      | errorAt {} .invalidDriver "transaction for an unknown driver"
    drivers := drivers.set! index tx.value
    for oid in targets do
      if values[oid.index]! == some tx.value then continue
      let obj := design.objects[oid.index]!
      unless Concurrent.valueInSubtype library 1024 obj.subtype tx.value do
        let decl ← library.names.getDeclaration obj.declaration
        errorAt decl.origin .typeMismatch
          s!"connected value violates its subtype at {timeFs} fs, delta {delta}"
      values := values.set! oid.index (some tx.value)
      events := events.push {timeFs, delta, object := oid, value := tx.value}
      changed := changed.insert oid.index
  let instants := state.trace.instants.push {timeFs, delta}
  let trace := {state.trace with events, instants}
  activate {state with values, drivers, pending, trace} changed

end LeanVHDL.Simulation
