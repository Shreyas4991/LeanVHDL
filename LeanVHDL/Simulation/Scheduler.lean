/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Process
import LeanVHDL.Simulation.Implicit
import LeanVHDL.Simulation.Network

/-!
# Scheduling signal updates and process timeouts

The scheduler runs every process once at initialization. Each later cycle commits
the transactions due at the earliest scheduled time together, records changes
and resumes each process awakened by a timeout or event once. A zero delay
keeps physical time fixed and advances the delta index. Postponed processes
resume on the same conditions but execute only after ordinary deltas settle.

Direct port connections propagate in the same update phase. An expression
connected to an input port has its own implicit assignment process.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value
open ResolvedCore.Semantic

/-- The earliest transaction or timeout. Equal times form a single batch. -/
def State.nextTime? (state : State) : Option Nat := Id.run do
  let mut next : Option Nat := none
  for pending in [state.pending, state.timers] do
    for (_, queue) in pending do
      if let some tx := queue.head? then
        next := some (min tx.timeFs (next.getD tx.timeFs))
  for process in state.processes do
    if let some time := process.wakeAt then
      next := some (min time (next.getD time))
  return next

/-- True when no transaction, attribute timer or process timeout can advance the simulation. -/
def State.quiescent (state : State) : Bool :=
  state.nextTime?.isNone

/-- Test the wait at the instant of resumption. A postponed process can
execute several deltas later, after its condition has become false again. -/
private def resumes (process : ProcessState) (snapshot : Snapshot) (budget : Nat) : Result Bool := do
  if process.wakeAt == some snapshot.now.timeFs then return true
  unless process.sensitivity.any (fun i => snapshot.history[i]!.lastEvent == some snapshot.now) do
    return false
  let some test := process.condition | return true
  return (← (test snapshot process.locals).run' budget) == boolValue true

/-- Run postponed continuations once at initialization and once per settled
physical time if awakened. Only initialization may create an immediate delta. -/
private def runPostponed (state : State) (snapshot : Snapshot) (initial : Bool) : Result State := do
  let mut processes := state.processes
  let mut pending := state.pending
  for process in state.processes, i in [:state.processes.size] do
    unless process.ready do continue
    let (suspended, updates) ← process.resume snapshot pending state.kernel.maxStatements
    if !initial then
      let now := snapshot.now.timeFs
      if suspended.wakeAt == some now || updates.any (fun _ q => q.head?.any (·.timeFs == now)) then
        errorAt process.origin .postponedDelta
          s!"postponed process caused a delta cycle at {now} fs, delta {snapshot.now.delta}"
    processes := processes.set! i {suspended with ready := false}
    pending := updates
  return {state with processes, pending}

/-- Resume each eligible process against one immutable snapshot. Remove a
postponed process's old timeout immediately so it cannot block settlement. -/
private def activate (state : State) (initial := false) : Result State := do
  let now : Instant := {timeFs := state.trace.timeFs, delta := state.trace.lastDelta}
  let snapshot : Snapshot := {now, history := state.history, drivers := state.drivers}
  let mut pending := state.pending
  let mut processes := state.processes
  let mut postponed := false
  for process in state.processes, i in [:state.processes.size] do
    if !initial && !process.ready then
      unless ← resumes process snapshot state.kernel.maxStatements do continue
    if process.postponed then
      postponed := true
      processes := processes.set! i {process with ready := true, wakeAt := none}
    else
      let (suspended, updates) ← process.resume snapshot pending state.kernel.maxStatements
      processes := processes.set! i suspended
      pending := updates
  let ordinary := {state with processes, pending}
  let result ← if postponed && (initial || ordinary.nextTime? != some now.timeFs) then
      runPostponed ordinary snapshot initial
    else pure ordinary
  let completion := if result.quiescent then Completion.quiescent else .active
  return {result with trace := {result.trace with completion}}

/-- Initialize drivers and execute all processes once. Scheduled transactions
take effect only in subsequent updates, including those due at time zero. -/
def start (checked : Concurrent.CheckedDesign) (limits : Limits := {}) : Result State := do
  let design := checked.design
  let (kernel, channels) ← prepareNetwork design limits.maxStatements
  let (kernel, processes) ← prepareProcesses kernel
  let drivers := design.drivers.map fun d => kernel.routes[kernel.slot d.target]!.initial
  let updates ← kernel.propagate drivers {}
  let history : Array History := updates.map fun u => {current := u.value, previous := u.value}
  let (history, timers) ← kernel.initializeAttributes history
  let mut signals := #[]
  let mut values := design.objects.map (·.initial)
  for signal in channels do
    let initial ← kernel.effective updates signal
    signals := signals.push {signal with initial}
    values := values.set! signal.object.index (some initial)
  activate {kernel, drivers, processes, pending := {}, values, history, timers, trace := {signals}} true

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
      history := history.modify i (·.record now update.value)
    for signal in state.trace.signals do
      let value ← state.kernel.effective updates signal
      let i := signal.object.index
      if values[i]! == some value then continue
      values := values.set! i (some value)
      events := events.push {timeFs, delta, object := signal.object, value}
  let (updated, timers) ← state.kernel.updateAttributes now history state.timers
  let instants := state.trace.instants.push now
  let trace := {state.trace with events, instants}
  activate {state with values, history := updated, drivers, pending, timers, trace}

end LeanVHDL.Simulation
