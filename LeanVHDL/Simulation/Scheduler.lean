/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.Simulation.Process

/-!
# Initialization and delta cycles

The scheduler runs every process once at initialization. Each later cycle commits
the pending transactions together, records changes and resumes the processes
sensitive to those changes. An activation can only affect the next cycle.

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
      type := obj.subtype.type, initial, origin := decl.origin}
    values := values.set! i (some initial)
    fanout := fanout.modify root.index (oid :: ·)
  return {signals, values, fanout := fanout.map List.reverse}

/-- Compile all active processes before running any of them. Each listener
is registered once for each signal that can resume it. -/
private def prepare (design : Concurrent.Design) (net : Network) : Result Kernel := do
  let library := design.program.behavior.library
  for inst in design.instances do
    if let .unbound id := inst.kind then
      errorAt (← library.names.getDeclaration id).origin .unsupported "unbound component in simulation"
    if let some (_, guard) := inst.guard then
      errorAt guard.origin .unsupported "block guards require implicit guard signal updates"
  let mut processes := #[]
  let mut listeners := Array.replicate design.objects.size []
  for i in [:design.processes.size] do
    let (action, inputs) ← prepareProcess design ⟨i⟩
    processes := processes.push action
    for oid in inputs do
      listeners := listeners.modify oid.index (i :: ·)
  let mut targets := #[]
  let mut driven : Std.TreeSet Nat := {}
  for driver in design.drivers do
    let i := driver.target.object.index
    if driven.contains i || net.fanout[i]!.isEmpty then
      let id := design.objects[i]!.declaration
      errorAt (← library.names.getDeclaration id).origin .invalidDriver "multiple scalar sources"
    driven := driven.insert i
    targets := targets.push net.fanout[i]!
  return {design, processes, listeners, targets}

/-- Activate each runnable process once in elaboration order, with a common snapshot. -/
private def activate (kernel : Kernel) (values : Values) (ready : Std.TreeSet Nat) :
    Result Pending := do
  let mut pending : Pending := {}
  for i in ready do
    let some action := kernel.processes[i]? | errorAt {} .invalidCore "missing simulation process"
    pending ← action values pending
  return pending

/-- Initialize scalar signals and drivers and execute all processes once. No
scheduled transaction has taken effect when this function returns. -/
def start (checked : Concurrent.CheckedDesign) : Result State := do
  let design := checked.design
  let net ← network design
  let kernel ← prepare design net
  let drivers ← design.drivers.mapM fun driver => do
    let some initial := net.values[driver.target.object.index]!
      | errorAt {} .invalidDriver "uninitialized driver"
    return initial
  let ready := Std.TreeSet.ofList (List.range kernel.processes.size)
  let pending ← activate kernel net.values ready
  return {kernel, drivers, pending, values := net.values, trace := {signals := net.signals}}

/-- True when no driver has a transaction left and all processes are suspended. -/
def State.quiescent (state : State) : Bool :=
  state.pending.isEmpty

/-- Commit one batch and run every process awakened by its effective changes.
Stepping a quiescent state leaves it unchanged. -/
def step (state : State) : Result State := do
  if state.quiescent then return state
  let delta := state.trace.lastDelta + 1
  let design := state.kernel.design
  let library := design.program.behavior.library
  let mut values := state.values
  let mut drivers := state.drivers
  let mut events := state.trace.events
  let mut ready : Std.TreeSet Nat := {}
  for (index, value) in state.pending do
    let some targets := state.kernel.targets[index]?
      | errorAt {} .invalidDriver "transaction for an unknown driver"
    drivers := drivers.set! index value
    for oid in targets do
      if values[oid.index]! == some value then continue
      let obj := design.objects[oid.index]!
      unless Concurrent.valueInSubtype library 1024 obj.subtype value do
        let decl ← library.names.getDeclaration obj.declaration
        errorAt decl.origin .typeMismatch s!"connected value violates its subtype at delta {delta}"
      values := values.set! oid.index (some value)
      events := events.push {timeFs := 0, delta, object := oid, value}
      for pid in state.kernel.listeners[oid.index]! do ready := ready.insert pid
  let pending ← activate state.kernel values ready
  return {state with values, drivers, pending, trace := {state.trace with events, lastDelta := delta}}

end LeanVHDL.Simulation
