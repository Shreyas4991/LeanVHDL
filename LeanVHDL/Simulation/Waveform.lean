/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Bindings
import LeanVHDL.Simulation.Projection

/-!
# Compiling signal assignments

Signal assignments select their drivers when the statement runs. Each
waveform element is evaluated once, checked against the selected target
and distributed across its scalar leaves. The resulting queues are projected
only after every value and delay has been evaluated.

Guarded assignments use the same projection rule when a false guard
schedules a disconnection. A null transaction has no driving value.
-/

namespace LeanVHDL.Simulation.Compiler

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Find the driver's identity for each target leaf within this process. -/
def driverIndices (ctx : Context) (selected : Concurrent.Selected) (origin : Origin) :
    Result (List Nat) :=
  selected.leaves.mapM fun leaf => do
    let route := ctx.kernel.routes[ctx.kernel.slot leaf]!
    let some index := route.drivers.find? (fun i => ctx.kernel.design.drivers[i]!.process == ctx.pid)
      | errorAt origin .invalidDriver "process has no driver for the selected signal"
    return index

/-- A delay must be an exact, nonnegative number of femtoseconds. -/
def delay (read : CompileRead) (ctx : Context) (e : Expr) :
    Compile (Snapshot → Locals → Runtime Nat) := do
  let duration ← read ctx e
  return fun values locals => do
    let .number n ← duration values locals
      | errorAt e.origin .typeMismatch "expected a physical delay"
    let some duration := Duration.ofRat? n .fs
      | errorAt e.origin .invalidLiteral "expected a nonnegative whole number of femtoseconds"
    return duration.timeFs

/-- Value and delay readers for one waveform element. A missing value
denotes a null transaction. A missing delay means the next delta. -/
private structure Element where
  /-- Expression to sample when the statement executes. -/
  value : Option ReadOperand
  /-- Relative delay in femtoseconds. -/
  after : Option (Snapshot → Locals → Runtime Nat)

/-- Flatten a checked value in target order, respecting the bounds of
each individual assignment in an aggregate target. -/
def scalarValues (library : Library) (target : Expr) (selected : List Concurrent.Selected)
    (operand : Operand) : Result (Array Value) := do
  if let [single] := selected then
    unless target.term matches .aggregate .. do
      single.subtype.checkDimensions operand.indices operand.components target.origin
  let parts ← distribute library target operand.value
  let mut flat := #[]
  for part in parts, destination in selected do
    unless Concurrent.valueInSubtype library 1024 destination.subtype part do
      errorAt target.origin .typeMismatch "assigned value violates the signal subtype"
    flat := flat ++ (← Concurrent.flattenValue 1024 destination.subtype part).toArray
  return flat

/-- Transpose the sampled waveform into one reverse queue per driver.
The first delay gives the default inertial rejection interval. -/
private def capture (library : Library) (target : Expr) (selected : List Concurrent.Selected)
    (width : Nat) (inputs : List Element) (snapshot : Snapshot) (locals : Locals) :
    Runtime (Nat × Array (List Transaction)) := do
  let mut queues := Array.replicate width []
  let mut previous := none
  let mut firstDelay := none
  for input in inputs do
    let mut flat := #[]
    if let some read := input.value then
      flat ← scalarValues library target selected (← read snapshot locals)
      unless flat.size == width do
        errorAt target.origin .invalidCore "driver count differs from the assigned scalar count"
    let offset := (← input.after.mapM (· snapshot locals)).getD 0
    if previous.any (· ≥ offset) then
      errorAt target.origin .invalidLiteral "waveform times must increase strictly"
    previous := some offset
    if firstDelay.isNone then firstDelay := some offset
    for i in [:width] do
      let tx : Transaction := {timeFs := snapshot.now.timeFs + offset, value := flat[i]?}
      queues := queues.modify i (tx :: ·)
  let some initial := firstDelay | errorAt target.origin .invalidCore "empty waveform"
  return (initial, queues)

/-- Project against the queues in effect after any impure operands ran. -/
private def projectQueues (indices : List Nat) (queues : Array (List Transaction))
    (rejection : Nat) (origin : Origin) : Runtime Unit := do
  let mut pending := (← get).pending
  for index in indices, queue in queues do
    let first :: later := queue.reverse
      | errorAt origin .invalidCore "missing element transaction"
    let waveform := Transaction.project (pending.getD index []) first later rejection
    pending := pending.insert index waveform
  modify fun state => {state with pending}

/-- Bind the target in its owner and the waveform in the caller's context.
These differ for an implicit input association. -/
def assignment (compile : CompileOperand) (ctx : Context) (target : Expr) (mode : Behavior.DelayMode)
    (elements : List Behavior.Transaction) (rhsOwner : InstanceId) : Compile Instruction := do
  let read := contents compile
  let destinations ← (Behavior.destinations target).mapM (signalTarget read ctx 1024)
  let inputs ← elements.mapM fun tx => do
    let value ← tx.value.mapM (compile {ctx with owner := rhsOwner})
    return Element.mk value (← tx.after.mapM (delay read ctx))
  let reject : Option (Snapshot → Locals → Runtime Nat) ← match mode with
    | .transport => pure (some (fun _ _ => pure 0))
    | .inertial limit => limit.mapM (delay read ctx)
  return .assign fun snapshot locals => do
    let selected ← destinations.mapM (· snapshot locals)
    let indices := (← selected.mapM (fun part => driverIndices ctx part target.origin)).flatten
    let library := ctx.kernel.design.program.behavior.library
    let (initial, queues) ← capture library target selected indices.length inputs snapshot locals
    let rejection := (← reject.mapM (· snapshot locals)).getD initial
    if rejection > initial then
      errorAt target.origin .invalidLiteral "rejection limit exceeds the first delay"
    projectQueues indices queues rejection target.origin

/-- Section 11.6 expands a false guard to one inertial null assignment per
scalar. Each uses its own disconnection delay, including the zero default. -/
def disconnect (read : CompileRead) (ctx : Context) (target : Expr) : Compile Instruction := do
  let destinations ← (Behavior.destinations target).mapM (signalTarget read ctx 1024)
  let delays := ctx.kernel.design.disconnectDelays
  return .assign fun snapshot locals => do
    for destination in destinations do
      let part ← destination snapshot locals
      let indices ← driverIndices ctx part target.origin
      for index in indices, leaf in part.leaves do
        let interval := delays.getD (leaf.object.index, leaf.path) 0
        let tx : Transaction := {timeFs := snapshot.now.timeFs + interval, value := none}
        modify fun state =>
          let projected := Transaction.project (state.pending.getD index []) tx [] interval
          {state with pending := state.pending.insert index projected}

end LeanVHDL.Simulation.Compiler
