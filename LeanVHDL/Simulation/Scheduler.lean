/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.Simulation.Execute
import LeanVHDL.Simulation.Network

/-!
# Scheduling signal updates and process timeouts

The scheduler runs every process once at initialization. Each later cycle commits
the transactions due at the earliest scheduled time together, records changes
and resumes each process awakened by a timeout or event once. A zero delay
keeps physical time fixed and advances the delta index.

Direct port connections propagate in the same update phase. An expression
connected to an input port has its own implicit assignment process.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value
open ResolvedCore.Semantic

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
private def activate (state : State) (initial := false) :
    Result State := do
  let now : Instant := {timeFs := state.trace.timeFs, delta := state.trace.lastDelta}
  let snapshot : Snapshot := {now, history := state.history, drivers := state.drivers}
  let mut pending := state.pending
  let mut processes := state.processes
  for process in state.processes, i in [:state.processes.size] do
    if !initial && process.wakeAt != some now.timeFs then
      unless process.sensitivity.any (fun i => state.history[i]!.lastEvent == some now) do continue
      if let some test := process.condition then
        if (← test snapshot process.locals) != boolValue true then continue
    let (suspended, updates) ← process.resume snapshot pending state.kernel.maxStatements
    processes := processes.set! i suspended
    pending := updates
  let result := {state with processes, pending}
  let completion := if result.quiescent then Completion.quiescent else .active
  return {result with trace := {result.trace with completion}}

/-- Initialize drivers and execute all processes once. Scheduled transactions
take effect only in subsequent updates, including those due at time zero. -/
def start (checked : Concurrent.CheckedDesign) (limits : Limits := {}) : Result State := do
  let design := checked.design
  let (kernel, channels) ← prepareNetwork design limits.maxStatements
  let processes ← (Array.range design.processes.size).mapM fun i => prepareProcess kernel ⟨i⟩
  let drivers := design.drivers.map fun d => kernel.routes[kernel.slot d.target]!.initial
  let updates ← kernel.propagate drivers {}
  let history : Array History := updates.map fun u => {current := u.value, previous := u.value}
  let mut signals := #[]
  let mut values := design.objects.map (·.initial)
  for signal in channels do
    let initial ← kernel.effective updates signal
    signals := signals.push {signal with initial}
    values := values.set! signal.object.index (some initial)
  activate {kernel, drivers, processes, pending := {}, values, history, trace := {signals}} true

/-- Commit one batch and run every process awakened by changes or timeouts.
A new physical time starts at delta zero. A quiescent state stays unchanged. -/
def step (state : State) : Result State := do
  let some timeFs := state.nextTime? | return state
  let delta := if timeFs == state.trace.timeFs then state.trace.lastDelta + 1 else 0
  let now : Instant := {timeFs, delta}
  let mut values := state.values
  let mut drivers := state.drivers
  let mut events := state.trace.events
  let mut pending := state.pending
  let mut active : Std.TreeSet Nat := {}
  for (index, queue) in state.pending do
    let tx :: later := queue | errorAt {} .invalidCore "empty driver queue"
    if tx.timeFs != timeFs then continue
    pending := if later.isEmpty then pending.erase index else pending.insert index later
    active := active.insert index
    drivers := drivers.set! index tx.value
  let mut history := state.history
  if !active.isEmpty then
    let updates ← state.kernel.propagate drivers active
    for update in updates, i in [:updates.size] do
      if !update.active then continue
      let old := history[i]!
      let next := {old with lastActive := some now}
      if old.current == update.value then
        history := history.set! i next
      else
        history := history.set! i {next with
          current := update.value, previous := old.current, lastEvent := some now}
    for signal in state.trace.signals do
      let value ← state.kernel.effective updates signal
      let i := signal.object.index
      if values[i]! == some value then continue
      values := values.set! i (some value)
      events := events.push {timeFs, delta, object := signal.object, value}
  let instants := state.trace.instants.push now
  let trace := {state.trace with events, instants}
  activate {state with values, history, drivers, pending, trace}

end LeanVHDL.Simulation
