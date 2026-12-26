/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Json
import LeanVHDL.Simulation.Scheduler
import LeanVHDL.Simulation.Vcd

/-!
# Timed VHDL simulation

Simulate a checked hierarchy with `run`, or elaborate a list of quoted or external
sources with `runFiles`. The scheduler advances to the earliest transaction or
timeout, preserving delta cycles within each physical time. Use `start` and
`step` to inspect individual updates or set `Limits.untilFs` for a bounded run.
Export the result with `Trace.toVcd` for settled signals or `Trace.toJson` for all deltas.
-/

namespace LeanVHDL.Simulation

open ResolvedCore ResolvedCore.Semantic

/-- Prepare named TEXT files from records without line endings. Each VHDL
external name is local to the run, including names containing slashes. -/
def Files.ofText (files : List (String × List String)) : Files :=
  files.map fun (name, lines) => (name, lines.toArray.map TextIO.characters)

/-- Decode the final contents of one TEXT file. Report a missing file or
non-character record separately from an existing empty file. -/
def Trace.textFile (trace : Trace) (name : String) : Except String (Array String) := do
  let some values := trace.files.lookup name | throw s!"no external file '{name}'"
  values.mapM fun value =>
    (TextIO.lineText value {}).mapError fun _ => s!"'{name}' contains a non-text record"

/-- Identify a driver or timeout responsible for continued execution. -/
private def exhausted (state : State) (next : Nat) (code : ErrorCode) (message : String) :
    Result Trace := do
  for (index, queue) in state.pending do
    if queue.head?.any (·.timeFs == next) then
      let target := state.kernel.design.drivers[index]!.target.object
      if let some signal := state.trace.signals.find? (·.object == target) then
        throw [{
          code, origin := signal.origin, path := signal.path,
          message := s!"{message}, pending signal {signal.path}"}]
  for (index, queue) in state.timers do
    if queue.head?.any (·.timeFs == next) then
      let signal := state.kernel.implicitSignals[index]!
      errorAt signal.origin code s!"{message}, pending signal attribute"
  let some process := state.processes.find? (·.wakeAt == some next)
    | errorAt {} .invalidCore "scheduled work has no driver or process"
  errorAt process.origin code message

/-- Run until quiescence, an explicit STD.ENV call, a severity stop or the time limit.
An interruption ends the run immediately and preserves the trace through the call.
Otherwise all deltas at the requested time complete. Exceeding the total
step or per-time delta budget produces a diagnostic. -/
def run (checked : Concurrent.CheckedDesign) (limits : Limits := {}) : Result Trace := do
  let mut state ← start checked limits
  for i in [:limits.maxSteps + 1] do
    let some next := state.nextTime? | return state.trace
    let now := state.trace.timeFs
    if let some stop := limits.untilFs then
      if next > stop then
        let instants := if now == stop then state.trace.instants
          else state.trace.instants.push {timeFs := stop}
        return {state.trace with instants, completion := .timeLimit}
    if next == now && state.trace.lastDelta ≥ limits.maxDeltas then
      return ← exhausted state next .deltaLimit
        s!"delta limit {limits.maxDeltas} reached at {now} fs"
    if i == limits.maxSteps then
      return ← exhausted state next .executionLimit
        s!"step limit {limits.maxSteps} reached at {now} fs, increase Limits.maxSteps (--max-steps on the command line)"
    state ← step state
  errorAt {} .invalidCore "unexpected end of simulation loop"

/-- The CLI and editor use the same elaboration policy. The cutoff is a
position in STANDARD.SEVERITY_LEVEL, ordered from NOTE through FAILURE. -/
def prepare (program : Concurrent.Program) (top : Concurrent.Top) (limits : Limits)
    (deniedBindings : List (DeclId × DeclId) := []) :
    Result (Except Concurrent.InitializationStop Concurrent.CheckedDesign) :=
  let cutoff := limits.stopSeverity.map fun level => match level with
    | .note => 0
    | .warning => 1
    | .error => 2
    | .failure => 3
  (Concurrent.elaborateUntil program top
    {fileInputs := some limits.fileInputs, maxLineLength := limits.maxLineLength,
     redactPaths := limits.redactPaths, deniedBindings} cutoff).run

/-- An initializer can stop before the network exists. In that case the
trace contains just the messages and external effects through the stop. -/
def runPrepared (prepared : Except Concurrent.InitializationStop Concurrent.CheckedDesign)
    (limits : Limits) : Result Trace := do
  match prepared with
  | .ok checked => run checked limits
  | .error stopped =>
    let messages ← stopped.notices.mapM fun (path, notice) => evaluationMessage path notice
    let files := stopped.files.getD (FileStore.start limits.fileInputs)
    return {
      signals := #[], messages, files := files.files
      outputLines := files.written, completion := .severityLimit}

/-- Elaborate the selected top and simulate it with the same driver identities
and source locations as the checked hierarchy. A VHDL `genericMap` binds
types, subprograms, packages and constants before port analysis. -/
def runFiles (files : List SourceFile) (top : Concurrent.Top) (limits : Limits := {})
    (genericMap : Option String := none) : Result Trace := do
  if genericMap.isSome && !top.generics.isEmpty then
    errorAt {} .invalidBinding "cannot combine a generic map with precomputed top-level values"
  let mapping := genericMap.map fun actuals =>
    {entity := top.entity, library := top.library, actuals : Units.RootMap}
  let program ← Concurrent.analyzeFilesWithBounds files false mapping
  runPrepared (← prepare program top limits) limits

end LeanVHDL.Simulation
