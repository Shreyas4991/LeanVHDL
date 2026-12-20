/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.History
import LeanVHDL.Simulation.Projection

/-!
# Updating signal-valued attributes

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
  selectionValue signal.source.assemble
    (signal.source.slots.map fun i => history[i]!.current) signal.origin

/-- Initialize attribute values without generating events. The initial bit of
TRANSACTION is unspecified by VHDL-2008 §14.7.5.2. LeanVHDL uses zero.
A DELAYED signal starts at the initial effective value and schedules the
initial transaction of its equivalent assignment process. -/
def Kernel.initializeAttributes (kernel : Kernel) (explicit : Array History) :
    Result (Array History × Pending) := do
  let mut history := explicit
  let mut timers : Pending := {}
  for signal in kernel.implicitSignals, i in [:kernel.implicitSignals.size] do
    let value ← match signal.kind with
      | .stable _ | .quiet _ => pure (boolValue true)
      | .transaction => pure (.enumeration 0)
      | .delayed timeFs => do
        let value ← sample signal history
        timers := timers.insert i [{timeFs, value}]
        pure value
    history := history.push {current := value, previous := value}
  return (history, timers)

/-- Commit due attribute transactions and schedule the next ones. A fresh
trigger at the expiry instant replaces the timer without a transient TRUE.
A zero interval is restored in the next delta, even at the end of a run. -/
def Kernel.updateAttributes (kernel : Kernel) (now : Instant) (prior : Array History)
    (scheduled : Pending) : Result (Array History × Pending) := do
  let mut history := prior
  let mut timers := scheduled
  for signal in kernel.implicitSignals, i in [:kernel.implicitSignals.size] do
    let slot := kernel.routes.size + i
    let old := history[slot]!
    let event := signal.source.slots.any fun j => history[j]!.lastEvent == some now
    let active := signal.source.slots.any fun j => history[j]!.lastActive == some now
    let mut queue := timers.getD i []
    let mut update := none
    if let tx :: later := queue then
      if tx.timeFs == now.timeFs then
        update := some tx.value
        queue := later
        timers := if later.isEmpty then timers.erase i else timers.insert i later
    match signal.kind with
    | .stable interval | .quiet interval =>
      let trigger := match signal.kind with
        | .stable _ => event
        | _ => active
      if trigger then
        update := some (boolValue false)
        timers := timers.insert i [{timeFs := now.timeFs + interval, value := boolValue true}]
    | .transaction =>
      if active then update := some (boolValue (old.current == .enumeration 0))
    | .delayed interval =>
      if event then
        let copy : Transaction := {timeFs := now.timeFs + interval, value := ← sample signal history}
        timers := timers.insert i (Transaction.project queue copy [] 0)
    if let some value := update then
      history := history.set! slot (old.record now value)
  return (history, timers)

end LeanVHDL.Simulation
