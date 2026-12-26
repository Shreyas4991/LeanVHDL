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

/-- The earliest transaction or timeout that can still run. Equal times form
a single batch. An interrupted run stays at its last instant. -/
def State.nextTime? (state : State) : Option Nat := Id.run do
  if state.trace.completion.interrupted then return none
  if !state.requests.isEmpty then return some state.trace.timeFs
  let mut next : Option Nat := none
  for pending in [state.pending, state.timers] do
    for (_, queue) in pending do
      if let some tx := queue.head? then
        next := some (min tx.timeFs (next.getD tx.timeFs))
  for process in state.processes do
    if let some time := process.wakeAt then
      next := some (min time (next.getD time))
  return next

/-- True for natural settlement. An interruption can leave future work queued. -/
def State.quiescent (state : State) : Bool :=
  !state.trace.completion.interrupted && state.nextTime?.isNone

/-- Test wake sources before allocating an activation. Multiple sensitivity
events and a coincident timeout still select the process only once. -/
private def triggered (process : ProcessState) (snapshot : Snapshot) : Bool :=
  process.wakeAt == some snapshot.now.timeFs ||
    process.sensitivity.any (fun i => snapshot.history[i]!.lastEvent == some snapshot.now)

/-- An expired deadline is sufficient. Otherwise test the condition in
the triggering delta, before any postponed execution is deferred. -/
private def resumes (process : ProcessState) (snapshot : Snapshot) : Runtime Bool := do
  if process.wakeAt == some snapshot.now.timeFs then return true
  let some test := process.condition | return true
  return (← test snapshot process.locals) == boolValue true

/-- Test the wait and evaluate the continuation in one message context.
A postponed process records readiness now and executes after settlement.
Condition evaluation and the resumed body each retain their own budget. -/
private def dispatch (process : ProcessState) (snapshot : Snapshot)
    (initial postponed : Bool) : Runtime ProcessState := do
  let budget := (← get).remaining
  let ready ← if !initial && !postponed then resumes process snapshot else pure true
  let process := {process with locals := ← flushLocals process.locals}
  unless ready do return process
  if process.postponed && !postponed then
    return {process with ready := true, wakeAt := none}
  modify fun a => {a with remaining := budget}
  let suspended ← process.resume snapshot
  if postponed && !initial then
    let now := snapshot.now.timeFs
    let log ← get
    if suspended.wakeAt == some now || !log.requests.isEmpty ||
        log.pending.any (fun _ q => q.head?.any (·.timeFs == now)) then
      errorAt process.origin .postponedDelta
        s!"postponed process caused a delta cycle at {now} fs, delta {snapshot.now.delta}"
  return {suspended with ready := false}

/-- Preserve messages even when a condition is false or a nested function
interrupts execution. A stopped state cannot dispatch another process. -/
private def runPhase (state : State) (snapshot : Snapshot) (initial postponed : Bool) :
    Result State := do
  let mut processes := state.processes
  let mut pending := state.pending
  let mut requests := state.requests
  let mut messages := state.trace.messages
  let mut storage := state.storage
  for process in state.processes, i in [:state.processes.size] do
    if process.ready != postponed then continue
    if !initial && !postponed && !triggered process snapshot then continue
    let design := state.kernel.design
    let proc := design.processes[i]!
    let path := proc.statementPath.getD design.instances[proc.owner.index]!.path
    let activation : Activation := {
      remaining := state.kernel.limits.maxStatements, process := ⟨i⟩, path, storage, pending, requests
      limits := state.kernel.limits, implicitSignals := state.kernel.implicitSignals
      stopSeverity := state.kernel.stopSeverity }
    let (result, log) ← (dispatch process snapshot initial postponed).run.run activation
    messages := messages ++ log.messages
    storage := log.storage
    pending := log.pending
    requests := log.requests
    match result with
    | .error completion =>
      return {state with
        processes, pending, requests, storage, trace := {state.trace with messages, completion, outputLines := storage.written, files := storage.files}}
    | .ok suspended =>
      processes := processes.set! i suspended
  return {state with
    processes, pending, requests, storage, trace := {state.trace with messages, outputLines := storage.written, files := storage.files}}

/-- Every eligible process reads the same snapshot. An interruption ends
the current phase immediately, including during initialization. -/
private def activate (state : State) (initial := false) : Result State := do
  if state.trace.completion.interrupted then return state
  let now : Instant := {timeFs := state.trace.timeFs, delta := state.trace.lastDelta}
  let snapshot : Snapshot := {now, history := state.history, drivers := state.drivers}
  let ordinary ← runPhase state snapshot initial false
  if ordinary.trace.completion.interrupted then return ordinary
  let result ← if (initial || ordinary.nextTime? != some now.timeFs) &&
      ordinary.processes.any (·.ready) then
    runPhase ordinary snapshot initial true
  else pure ordinary
  if result.trace.completion.interrupted then return result
  let completion := if result.quiescent then Completion.quiescent else .active
  return {result with trace := {result.trace with completion}}

/-- Timestamp resolver reports before running processes. In a later
delta only active groups contribute messages. A composite contributes once. -/
private def resolutionLog (trace : Trace) (updates : Array Update) (now : Instant)
    (cutoff : Option Severity) (initial := false) : Trace := Id.run do
  let mut messages := trace.messages
  for update in updates do
    if !initial && !update.active then continue
    for message in update.messages do
      messages := messages.push {message with instant := now}
      if cutoff.any (fun level => compare message.severity level != .lt) then
        return {trace with messages, completion := .severityLimit}
  return {trace with messages}

/-- Each run chooses its severity cutoff after elaboration. Keep the triggering
message and the file state at that point, excluding later initializer writes. -/
private def initializationLog (design : Concurrent.Design) (trace : Trace)
    (cutoff : Option Severity) : Result (Trace × Option FileStore) := do
  let mut messages := #[]
  for (path, notice) in design.initialNotices do
    let message ← evaluationMessage path notice
    messages := messages.push message
    if cutoff.any (fun level => compare message.severity level != .lt) then
      return ({trace with messages, completion := .severityLimit}, notice.files)
  return ({trace with messages}, design.initialFiles)

/-- Preserve addresses held by protected objects, including holes left
by deallocation. File handles and private members occupy separate maps. -/
private def initialHeap (design : Concurrent.Design) : Std.TreeMap Nat Operand := Id.run do
  let mut heap : Std.TreeMap Nat Operand := {}
  for entry in design.initialHeap, address in [:design.initialHeap.size] do
    let some cell := entry | continue
    heap := heap.insert address {value := cell.value, indices := cell.subtype.indices}
  return heap

/-- A design elaborated with file inputs already contains their effects.
Replacing those records requires elaborating again. A low-level caller
may defer file initialization until now by leaving fileInputs unset. -/
private def initialStorage (design : Concurrent.Design) (limits : Limits) : Result Storage := do
  let files ← if let some previous := design.initialFiles then do
      if (!limits.files.isEmpty || !limits.inputLines.isEmpty) &&
          design.limits.fileInputs != some limits.fileInputs then
        errorAt {} .invalidBinding "file inputs changed after elaboration"
      pure previous
    else pure (FileStore.start limits.fileInputs)
  let slots := max design.objects.size design.privateFiles.size
  return {
    toFileStore := files
    maxLength := limits.maxLineLength
    next := max (Concurrent.objectHandle slots) design.initialHeap.size
    heap := initialHeap design}

/-- A port conversion has an execution budget and shares the current run's
storage. Its reports belong to the caller instance, outside any process. -/
private def networkActivation (kernel : Kernel) (storage : Storage) : Activation :=
  {limits := kernel.limits, storage, remaining := kernel.limits.maxStatements
   process := ⟨0⟩, inConversion := true
   path := kernel.design.instances[kernel.design.root.index]!.path
   implicitSignals := kernel.implicitSignals, stopSeverity := kernel.stopSeverity}

/-- Keep observable effects when a conversion stops simulation. A stopped
update has no complete network value to commit. -/
private def networkLog (trace : Trace) (log : Activation) (result : Except Completion α) : Trace :=
  {trace with messages := trace.messages ++ log.messages
              completion := match result with | .error reason => reason | .ok _ => trace.completion
              files := log.storage.files, outputLines := log.storage.written}

/-- Recover files and protected receivers before converting any port.
Process variable initializers subsequently see the settled signal values. -/
private def initialNetwork (kernel : Kernel) (channels : Array Signal)
    (drivers : Array (Option Value)) (processes : Array ProcessState) (resources : Initialize) :
    Result (Trace × Storage × Array History) := do
  let design := kernel.design
  let (reports, files) ← initializationLog design {signals := channels} kernel.stopSeverity
  let storage ← initialStorage {design with initialFiles := files} kernel.limits
  let initial : Array History := kernel.routes.map fun r => {current := r.initial, previous := r.initial}
  if reports.completion.interrupted then return (reports, storage, initial)
  let snapshot : Snapshot := {now := {}, history := initial, drivers}
  let prepare : Runtime (Array Update) := do
    discard <| resources snapshot processes
    kernel.propagate snapshot {}
  let (result, log) ← prepare.run.run (networkActivation kernel storage)
  let trace := networkLog reports log result
  let .ok updates := result | return (trace, log.storage, initial)
  let history : Array History := updates.map fun u =>
    {current := u.value, previous := u.value, registerValue := u.registerValue}
  return (resolutionLog trace updates {} kernel.stopSeverity true, log.storage, history)

/-- Initialize drivers and execute all processes once. Scheduled transactions
take effect only in subsequent updates, including those due at time zero. -/
def start (checked : Concurrent.CheckedDesign) (limits : Limits := {}) : Result State := do
  let design := checked.design
  let (kernel, channels) ← prepareNetwork design limits
  let (kernel, processes, resources, setup) ← prepareProcesses {kernel with stopSeverity := limits.stopSeverity}
  let drivers := design.drivers.map fun d => some kernel.routes[kernel.slot d.target]!.initial
  let (reports, storage, history) ← initialNetwork kernel channels drivers processes resources
  let activation : Activation := {
    limits, storage, remaining := limits.maxStatements, process := ⟨0⟩, path := design.instances[design.root.index]!.path
    implicitSignals := kernel.implicitSignals, stopSeverity := kernel.stopSeverity}
  let activation := {activation with messages := reports.messages}
  let (result, log) ← if reports.completion.interrupted then
      pure (.error reports.completion, activation)
    else (setup {now := {}, history, drivers} processes).run.run activation
  let processes := result.toOption.getD processes
  let storage := log.storage
  let completion := match result with | .error reason => reason | .ok _ => Completion.active
  let state ← State.updateImplicit {
    kernel, drivers, processes, pending := {}, values := #[], history, storage
    trace := {signals := channels, messages := log.messages, completion, files := storage.files, outputLines := storage.written} } {} true
  let mut signals := #[]
  let mut values := design.objects.map (·.initial)
  for signal in channels do
    let initial ← kernel.effective state.history signal
    signals := signals.push {signal with initial}
    values := values.set! signal.object.index (some initial)
  let initial := {state with values, trace := {state.trace with signals}}
  if completion.interrupted then return initial
  activate initial true

/-- Record changes after propagation and implicit signal updates. Consume the
current trace here so appending an event can reuse its array. Retaining a second
reference in the scheduler would copy the entire event history at every edge. -/
private def recordChanges (kernel : Kernel) (history : Array History) (now : Instant)
    (previous : Values) (trace : Trace) : Result (Values × Trace) := do
  let mut values := previous
  let mut events := trace.events
  for signal in trace.signals do
    let value ← kernel.effective history signal
    let i := signal.object.index
    if values[i]! == some value then continue
    values := values.set! i (some value)
    events := events.push {timeFs := now.timeFs, delta := now.delta, object := signal.object, value}
  return (values, {trace with events})

/-- Commit one batch and run every process awakened by changes or timeouts.
A new physical time starts at delta zero. A quiescent state stays unchanged. -/
def step (state : State) : Result State := do
  let some timeFs := state.nextTime? | return state
  let delta := if timeFs == state.trace.timeFs then state.trace.lastDelta + 1 else 0
  let now : Instant := {timeFs, delta}
  let mut drivers := state.drivers
  let mut pending := state.pending
  let mut active : Std.TreeSet Nat := {}
  for (index, queue) in state.pending do
    let tx :: later := queue | errorAt {} .invalidCore "empty driver queue"
    if tx.timeFs != timeFs then continue
    pending := if later.isEmpty then pending.erase index else pending.insert index later
    active := active.insert index
    drivers := drivers.set! index tx.value
  let forces := state.forces.commit state.requests
  let changed := !active.isEmpty || !state.requests.isEmpty
  let mut history := state.history
  let mut storage := state.storage
  let mut trace := {state.trace with instants := state.trace.instants.push now}
  if changed then
    let propagate := state.kernel.propagate {now, history, drivers} active forces state.requests
    let (result, log) ← propagate.run.run (networkActivation state.kernel storage)
    storage := log.storage
    trace := networkLog trace log result
    let .ok updates := result | return {state with trace, storage, pending, drivers, forces, requests := {}}
    trace := resolutionLog trace updates now state.kernel.stopSeverity
    for update in updates, i in [:updates.size] do
      if !update.active then continue
      history := history.modify i fun h =>
        {h.record now update.value with registerValue := update.registerValue}
  let mut updated ← State.updateImplicit
    {state with drivers, history, pending, trace, storage, forces, requests := {}} now false
  if changed || !updated.kernel.implicitUpdates.isEmpty then
    let (values, recorded) ← recordChanges updated.kernel updated.history now updated.values updated.trace
    updated := {updated with values, trace := recorded}
  if updated.trace.completion.interrupted then return updated
  activate updated

end LeanVHDL.Simulation
