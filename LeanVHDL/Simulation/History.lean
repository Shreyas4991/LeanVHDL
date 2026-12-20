/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Basic

/-!
# Signal history and clock edges

A process observes a single snapshot throughout its activation. Edge functions
compare consecutive effective values only in the delta that changed the signal.
For a vector, the previous value is the whole vector before its latest event.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value
open ResolvedCore.Semantic

/-- Assemble a selection in declared order, including null and one-element vectors. -/
def selectionValue (vector : Bool) (items : List Value) (origin : Origin) : Result Value := do
  if vector then return .array items
  let [single] := items | errorAt origin .invalidCore "expected a single scalar element"
  return single

/-- Select the most recent instant, using delta order to break physical-time ties. -/
private def latest (times : List (Option Instant)) : Option Instant :=
  times.foldl (fun best next => match best, next with
    | some a, some b =>
      if a.timeFs > b.timeFs || (a.timeFs == b.timeFs && a.delta > b.delta) then some a else some b
    | none, _ => next
    | _, none => best) none

/-- Elapsed time attributes return TIME'HIGH before the first matching update.
The upper bound follows the embedded STD.STANDARD declaration in femtoseconds. -/
private def elapsed (now : Instant) (last : Option Instant) : Value :=
  .number (match last with
    | some instant => Rat.ofInt (now.timeFs - instant.timeFs : Nat)
    | none => 9223372036854775807)

/-- Bind a signal attribute to the selected leaves. A transaction rewriting
the current value only changes ACTIVE and LAST_ACTIVE. -/
def historyAttribute (slots : List Nat) (vector : Bool) (name : String) (origin : Origin) :
    Result ReadValue := do
  unless ["event", "active", "last_event", "last_active", "last_value"].contains name do
    errorAt origin .unsupported s!"unsupported simulation attribute '{name}'"
  return fun snapshot _ => do
    let leaves := slots.map (snapshot.history[·]!)
    let last := latest (leaves.map (·.lastEvent))
    let active := latest (leaves.map (·.lastActive))
    match name with
    | "event" => return boolValue (last == some snapshot.now)
    | "active" => return boolValue (active == some snapshot.now)
    | "last_event" => return elapsed snapshot.now last
    | "last_active" => return elapsed snapshot.now active
    | _ =>
      liftM <| selectionValue vector (leaves.map fun h =>
        if h.lastEvent == last then h.previous else h.current) origin

/-- Convert a scalar BIT, BOOLEAN or STD_ULOGIC value to the IEEE edge domain. -/
private def edgeLevel (type : TypeId) (value : Value) (origin : Origin) : Result Logic := do
  if let .enumeration n := value then
    if type == Builtin.logic then
      if let some level := Logic.all[n]? then return level
    else if (type == Builtin.bit || type == Builtin.boolean) && n < 2 then
      return if n == 0 then .zero else .one
  errorAt origin .typeMismatch "expected a bit, boolean or IEEE logic level"

/-- Evaluate an edge against the current delta, including weak logic levels. -/
def edgeTest (slot : Nat) (type : TypeId) (rising : Bool) (origin : Origin) : ReadValue :=
  fun snapshot _ => do
    let h := snapshot.history[slot]!
    let event := h.lastEvent == some snapshot.now
    let before ← edgeLevel type h.previous origin
    let after ← edgeLevel type h.current origin
    let edge := if rising then Logic.risingEdge else Logic.fallingEdge
    return boolValue (edge event before after)

end LeanVHDL.Simulation
