/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent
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

open ResolvedCore hiding Value
open ResolvedCore.Semantic

/-- Resource bounds for one simulation run. -/
structure Limits where
  /-- Maximum number of update cycles at one physical time. Initialization costs zero. -/
  maxDeltas : Nat := 1000
  deriving Repr, Inhabited

/-- A trace channel corresponding to one scalar signal or port. -/
structure Signal where
  /-- Instance-specific object ID, also used in events. -/
  object : ObjectId
  /-- Local name from the declaration, shared by every instance. -/
  name : String
  /-- Enumeration labels in position order, empty for numeric types. -/
  literals : Array String
  /-- Elaborated instance path followed by the declared signal name. -/
  path : String
  /-- Nominal type for interpreting numbers and enumeration positions. -/
  type : Concurrent.TypeIdentity
  /-- Effective value before the first process activation. -/
  initial : Value
  /-- Declaration site for navigation and diagnostics. -/
  origin : Origin
  deriving Repr, BEq, Inhabited

/-- A change of effective value. A transaction that rewrites the current value
does not produce an event. -/
structure Event where
  /-- Physical time in femtoseconds from the start of simulation. -/
  timeFs : Nat
  /-- One-based update cycle within this time step. -/
  delta : Nat
  /-- Signal whose effective value changed. -/
  object : ObjectId
  /-- Effective value after all driver updates in this cycle. -/
  value : Value
  deriving Repr, BEq, Inhabited

/-- Initial state and sparse changes, including the final cycle even if it had no events. -/
structure Trace where
  /-- Signals in elaborated object order. -/
  signals : Array Signal
  /-- Changes in chronological order. Events at one time and delta are simultaneous. -/
  events : Array Event := #[]
  /-- Most recent completed delta at time zero. Zero denotes initialization. -/
  lastDelta : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Look up a full instance path or an unambiguous local declaration name. -/
def Trace.signal? (trace : Trace) (name : String) : Option Signal := do
  let [signal] := trace.signals.toList.filter fun s => s.path == name || s.name == name
    | none
  return signal

/-- Return a signal's initial value at delta zero followed by its changes at time zero.
Supply the full path or a unique local name. -/
def Trace.samples (trace : Trace) (path : String) : Option (List (Nat × Value)) := do
  let signal ← trace.signal? path
  let changes := trace.events.toList.filterMap fun event =>
    if event.object == signal.object then some (event.delta, event.value) else none
  return (0, signal.initial) :: changes

/-- Current object values by elaborated object ID. Signals are read from this
immutable snapshot throughout a process execution phase. -/
abbrev Values := Array (Option Value)

/-- Transactions due at the next delta, keyed by driver index. A later assignment
from the same process replaces its earlier transaction for that driver. -/
abbrev Pending := Std.TreeMap Nat Value

/-- An activation reads the current values and schedules transactions without
making them visible to other processes in the same delta. -/
abbrev Activation := Values → Pending → Result Pending

/-- Static connections and process code shared by successive simulation states. -/
structure Kernel where
  /-- Checked hierarchy supplying object identities, subtypes and source locations. -/
  design : Concurrent.Design
  /-- Process actions in elaborated process order. -/
  processes : Array Activation
  /-- Process indices sensitive to each object, keyed by object index. -/
  listeners : Array (List Nat)
  /-- Scalar objects that share each driver's effective value, keyed by driver index. -/
  targets : Array (List ObjectId)

/-- Simulation state at the end of initialization or one complete simulation cycle. -/
structure State where
  /-- Immutable process code and signal routing. -/
  kernel : Kernel
  /-- Effective values available for the next process activation. -/
  values : Values
  /-- Current driving value of every elaborated driver, in driver order. -/
  drivers : Array Value
  /-- Transactions scheduled by the last activation phase. Empty at quiescence. -/
  pending : Pending
  /-- All observations so far. -/
  trace : Trace

end LeanVHDL.Simulation
