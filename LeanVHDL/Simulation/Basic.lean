/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent
import LeanVHDL.Time
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
# Scalar simulation state and traces

A simulation starts with the effective values of the elaborated signals. The trace
records subsequent changes in simulation order. The scheduler keeps driver transactions
separate from the values that processes can currently observe.

Object, driver and process IDs refer to the checked hierarchy supplied by the caller.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Resource bounds for one simulation run. -/
structure Limits where
  /-- Maximum number of update cycles at one physical time. Initialization costs zero. -/
  maxDeltas : Nat := 1000
  /-- Inclusive physical stop time in femtoseconds. All deltas at the bound run. -/
  untilFs : Option Nat := none
  /-- Maximum total update cycles, including physical time advances. -/
  maxSteps : Nat := 10000
  /-- Maximum instructions a process may execute without suspending. -/
  maxStatements : Nat := 10000
  deriving Repr, Inhabited

/-- Run through the given inclusive stop time using the default safety bounds.
For example, `Limits.untilTime (.of 100 .ns)` runs through 100 ns. -/
def Limits.untilTime (stop : Duration) : Limits :=
  {untilFs := some stop.timeFs}

/-- A trace channel corresponding to one scalar signal or port. -/
structure Signal where
  /-- Instance-specific object ID, also used in events. -/
  object : ObjectId
  /-- Local name from the declaration, shared by every instance. -/
  name : String
  /-- Enumeration labels in position order, empty for numeric types. -/
  literals : Array String
  /-- Instance names from root to owner, preserving dots in extended identifiers. -/
  hierarchy : Array String := #[]
  /-- Elaborated instance path followed by the declared signal name. -/
  path : String
  /-- Nominal type for interpreting numbers and enumeration positions. -/
  type : Concurrent.TypeIdentity
  /-- Effective value before the first process activation. -/
  initial : Value
  /-- Declaration site for navigation and diagnostics. -/
  origin : Origin
  deriving Repr, BEq, Inhabited

/-- A simulation instant. Advancing physical time resets the delta index. -/
structure Instant where
  /-- Exact elapsed time in femtoseconds. -/
  timeFs : Nat := 0
  /-- Zero at initialization and on arrival at a new physical time. -/
  delta : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Physical time of this instant, independent of its delta index. -/
def Instant.time (instant : Instant) : Duration := ⟨instant.timeFs⟩

/-- Reason that the trace currently ends at its last instant. -/
inductive Completion where
  /-- Stepping can continue from the current state. -/
  | active
  /-- No transactions or process timeouts remain. -/
  | quiescent
  /-- The next scheduled work lies beyond the requested physical time. -/
  | timeLimit
  deriving Repr, BEq, Inhabited

/-- A change of effective value. A transaction that rewrites the current value
does not produce an event. -/
structure Event where
  /-- Physical time in femtoseconds from the start of simulation. -/
  timeFs : Nat
  /-- Delta index within this time step, starting at zero. -/
  delta : Nat
  /-- Signal whose effective value changed. -/
  object : ObjectId
  /-- Effective value after all driver updates in this cycle. -/
  value : Value
  deriving Repr, BEq, Inhabited

/-- Physical time of this signal change, ready for conversion with `Duration.inUnit`. -/
def Event.time (event : Event) : Duration := ⟨event.timeFs⟩

/-- Initial state and sparse changes, including the final cycle even if it had no events. -/
structure Trace where
  /-- Signals in elaborated object order. -/
  signals : Array Signal
  /-- Changes in chronological order. Events at one time and delta are simultaneous. -/
  events : Array Event := #[]
  /-- Initial instant and each completed update, including wake-ups with no changes.
  A requested stop between updates adds a final observation at the bound. -/
  instants : Array Instant := #[{}]
  /-- Current execution status, including whether the run reached its time limit. -/
  completion : Completion := .active
  deriving Repr, BEq, Inhabited

/-- Physical time at the end of the observation window, in femtoseconds. -/
def Trace.timeFs (trace : Trace) : Nat :=
  (trace.instants.back?.getD {}).timeFs

/-- Elapsed time at the end of the observation window. -/
def Trace.elapsed (trace : Trace) : Duration := ⟨trace.timeFs⟩

/-- Delta index at the end of the observation window. -/
def Trace.lastDelta (trace : Trace) : Nat :=
  (trace.instants.back?.getD {}).delta

/-- Look up a full instance path or an unambiguous local declaration name. -/
def Trace.signal? (trace : Trace) (name : String) : Option Signal := do
  let [signal] := trace.signals.toList.filter fun s => s.path == name || s.name == name
    | none
  return signal

/-- Return the initial value and all changes with their exact physical times and deltas.
Supply the full path or a unique local name. -/
def Trace.history (trace : Trace) (path : String) : Option (List (Instant × Value)) := do
  let signal ← trace.signal? path
  let changes := trace.events.toList.filterMap fun event =>
    if event.object != signal.object then none
    else some ({timeFs := event.timeFs, delta := event.delta}, event.value)
  return ({}, signal.initial) :: changes

/-- Delta-indexed samples for a zero-time trace. Use `history` for timed traces. -/
def Trace.samples (trace : Trace) (path : String) : Option (List (Nat × Value)) := do
  guard (trace.timeFs == 0)
  return (← trace.history path).map fun (instant, value) => (instant.delta, value)

/-- Current object values by elaborated object ID. Signals are read from this
immutable snapshot throughout a process execution phase. -/
abbrev Values := Array (Option Value)

/-- A driver update evaluated when a signal assignment executes. -/
structure Transaction where
  /-- Absolute due time in femtoseconds. A zero delay targets the next delta. -/
  timeFs : Nat
  /-- Driving value captured at assignment time. -/
  value : Value
  deriving Repr, BEq, Inhabited

/-- Nonempty projected waveforms by driver index, in increasing due-time order. -/
abbrev Pending := Std.TreeMap Nat (List Transaction)

/-- Loop parameters and constant procedure arguments in the current lexical scope. -/
abbrev Locals := List (DeclId × Value)

/-- A scalar expression bound to its elaborated instance and lexical scope. -/
abbrev ReadValue := Values → Locals → Result Value

/-- Process instructions retain the rest of each loop and call across waits.
An assignment evaluates against a shared signal snapshot and the current frame. -/
inductive Instruction where
  /-- Schedule transactions on the bound driver at the current time. -/
  | assign (schedule : Nat → Values → Locals → Pending → Result Pending)
  /-- Choose a statement sequence at execution time. -/
  | branch (test : ReadValue) (yes no : List Instruction)
  /-- Suspend on a set of signals, an optional delay or both. -/
  | suspend (signals : List ObjectId) (delay : Option (Values → Locals → Result Nat))
  /-- Evaluate the discrete bounds once on entry to a for loop. -/
  | forLoop (parameter : DeclId) (bounds : Values → Locals → Result Concurrent.Bounds)
      (body : List Instruction)
  /-- Resume a for loop at the next discrete value without expanding its range. -/
  | iteration (parameter : DeclId) (value : Value) (direction : Direction)
      (remaining : Nat) (body : List Instruction)
  /-- Recheck a while condition or repeat an unconditional loop. -/
  | repeatLoop (test : Option ReadValue) (body : List Instruction)
  /-- Evaluate input actuals once on entry to a procedure. -/
  | call (inputs : List (DeclId × ReadValue)) (body : List Instruction)
  /-- Restore the caller's lexical bindings on return. -/
  | restore (locals : Locals)

/-- A compiled process and its suspended continuation. A process restarts its
body after the last statement, as required for an implicit process loop. -/
structure ProcessState where
  /-- Source site for reporting execution limits. -/
  origin : Origin
  /-- Code to restart when execution reaches the end of the process. -/
  body : List Instruction
  /-- Remaining instructions, including loop iterations and caller continuations. -/
  rest : List Instruction := []
  /-- Values retained across suspension. -/
  locals : Locals := []
  /-- Signals that can resume this particular wait. -/
  sensitivity : List ObjectId := []
  /-- Absolute timeout in femtoseconds, absent for an indefinite wait. -/
  wakeAt : Option Nat := none

/-- Static connections shared by successive simulation states. -/
structure Kernel where
  /-- Checked hierarchy supplying object identities, subtypes and source locations. -/
  design : Concurrent.Design
  /-- Scalar objects that share each driver's effective value, keyed by driver index. -/
  targets : Array (List ObjectId)
  /-- Per-activation execution bound. -/
  maxStatements : Nat

/-- Simulation state at the end of initialization or one complete simulation cycle. -/
structure State where
  /-- Immutable signal routing and design metadata. -/
  kernel : Kernel
  /-- Suspended processes in elaboration order. -/
  processes : Array ProcessState
  /-- Effective values available for the next process activation. -/
  values : Values
  /-- Current driving value of every elaborated driver, in driver order. -/
  drivers : Array Value
  /-- Future driver waveforms, including transactions due in the next delta. -/
  pending : Pending
  /-- All observations so far. -/
  trace : Trace

end LeanVHDL.Simulation
