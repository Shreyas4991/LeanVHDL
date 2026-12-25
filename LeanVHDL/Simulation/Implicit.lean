/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.History
import LeanVHDL.Simulation.Projection

/-!
# Updating block guards and signal-valued attributes

The scheduler evaluates implicit signals in dependency order before resuming
processes. Block guards observe activity even when the value is unchanged,
and direct input connections propagate a guard within the same cycle.

STABLE, QUIET and TRANSACTION respond in the update phase of their source.
DELAYED behaves like a transport assignment, including a delta of latency
for a zero delay. Attribute histories share the process snapshot with explicit
signals, so sensitivity lists can observe their events directly.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value
open ResolvedCore.Semantic

/-- Apply an active transaction. Only an effective change advances LAST_VALUE
and LAST_EVENT. -/
def History.record (old : History) (now : Instant) (value : Value) : History :=
  if value == old.current then {old with lastActive := some now}
  else {current := value, previous := old.current, lastEvent := some now, lastActive := some now}

/-- Read the whole source of a transport copy in declared order. -/
private def sample (signal : ImplicitSignal) (history : Array History) : Result Value :=
  selectionValue signal.source.shape
    (signal.source.slots.map fun i => history[i]!.current) signal.origin

/-- A delayed assignment is one transport transaction on the whole
source. Every scalar target is active on delivery, but only changed
leaves record an event. A null array contributes no history slots. -/
private def deliver (signal : ImplicitSignal) (history : Array History) (now : Instant)
    (value : Value) (initial := false) : Result (Array History) := do
  let values ← match signal.kind, signal.source.shape with
    | .delayed _, some subtype => Concurrent.flattenValue 1024 subtype value
    | _, _ => pure [value]
  unless values.length == signal.width do
    errorAt signal.origin .invalidCore "implicit signal width mismatch"
  if initial && signal.firstSlot != history.size then
    errorAt signal.origin .invalidCore "implicit signals initialized out of order"
  let mut result := history
  for item in values, slot in [signal.firstSlot:signal.firstSlot + values.length] do
    if initial then result := result.push {current := item, previous := item}
    else result := result.modify slot (·.record now item)
  return result

/-- Initialize the effective value without recording a change. The
equivalent process for DELAYED also schedules an initial assignment. -/
private def initializeAttribute (signal : ImplicitSignal) (i : Nat) (history : Array History)
    (scheduled : Pending) : Result (Array History × Pending) := do
  let mut timers := scheduled
  let value ← match signal.kind with
    | .stable _ | .quiet _ => pure (boolValue true)
    | .transaction => pure (.enumeration 0)
    | .delayed timeFs => do
      let value ← sample signal history
      timers := timers.insert i [{timeFs, value := some value}]
      pure value
  return (← deliver signal history {} value true, timers)

/-- A fresh trigger at the expiry instant replaces the timer without
a transient TRUE. Each transaction bit toggles at most once per cycle. -/
private def attributeUpdate (kernel : Kernel) (i : Nat) (now : Instant) (initial : Bool)
    (history : Array History) (scheduled : Pending) : Result (Array History × Pending) := do
  let signal := kernel.implicitSignals[i]!
  if initial then return ← initializeAttribute signal i history scheduled
  let mut timers := scheduled
  let event := signal.source.slots.any fun j => history[j]!.lastEvent == some now
  let active := signal.source.slots.any fun j => history[j]!.lastActive == some now
  let mut queue := timers.getD i []
  let mut update := none
  if let tx :: later := queue then
    if tx.timeFs == now.timeFs then
      update := tx.value
      queue := later
      timers := if later.isEmpty then timers.erase i else timers.insert i later
  match signal.kind with
  | .stable interval | .quiet interval =>
    let trigger := match signal.kind with
      | .stable _ => event
      | _ => active
    if trigger then
      update := some (boolValue false)
      timers := timers.insert i [{timeFs := now.timeFs + interval, value := some (boolValue true)}]
  | .transaction =>
    if active then update := some (boolValue (history[signal.firstSlot]!.current == .enumeration 0))
  | .delayed interval =>
    if event then
      let copy : Transaction := {timeFs := now.timeFs + interval, value := some (← sample signal history)}
      timers := timers.insert i (Transaction.project queue copy [] 0)
  if let some value := update then
    return (← deliver signal history now value, timers)
  return (history, timers)

/-- Set the starting value without creating an event, or record activity
at the current instant during a later update. -/
private def commit (history : Array History) (slot : Nat) (now : Instant) (initial : Bool)
    (value : Value) : Array History :=
  if initial then history.set! slot {current := value, previous := value}
  else history.modify slot (·.record now value)

/-- Run the frozen dependency order for both initialization and normal
updates, including cycles due solely to attribute timers. Guard conditions
use the usual expression evaluator and retain reports and interruptions. -/
def State.updateImplicit (state : State) (now : Instant) (initial : Bool) : Result State := do
  let kernel := state.kernel
  let mut history := state.history
  let mut timers := state.timers
  let mut storage := state.storage
  let mut trace := state.trace
  for update in kernel.implicitUpdates do
    match update with
    | .attribute_ i =>
      (history, timers) ← attributeUpdate kernel i now initial history timers
    | .input slot parent =>
      let source := history[parent]!
      if initial || source.lastActive == some now then
        let value := state.forces.effective.getD slot source.current
        history := commit history slot now initial value
    | .guard_ slot sources read path =>
      unless initial || sources.any (fun j => history[j]!.lastActive == some now) do continue
      let activation : Activation := {
        remaining := kernel.limits.maxStatements, process := ⟨kernel.design.processes.size⟩
        path, storage, limits := kernel.limits, implicitSignals := kernel.implicitSignals
        stopSeverity := kernel.stopSeverity }
      let snapshot : Snapshot := {now, history, drivers := state.drivers}
      let (result, log) ← (read snapshot []).run.run activation
      storage := log.storage
      trace := {trace with messages := trace.messages ++ log.messages, outputLines := storage.written, files := storage.files}
      match result with
      | .ok value => history := commit history slot now initial value
      | .error completion =>
        trace := {trace with completion}
        break
  return {state with history, timers, storage, trace}

end LeanVHDL.Simulation
