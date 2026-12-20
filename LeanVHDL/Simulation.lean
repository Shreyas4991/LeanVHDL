/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.Simulation.Scheduler

/-!
# Zero-delay VHDL simulation

Simulate a checked hierarchy with `run`, or elaborate a list of quoted or external
sources with `runFiles`. A successful run returns a sparse trace at quiescence.
Use `start` and `step` to inspect individual delta cycles.

This scheduler supports scalar, single-driver nets and processes that suspend on
a fixed set of signals. Physical delays and timed waits require a timed scheduler.
-/

namespace LeanVHDL.Simulation

open ResolvedCore ResolvedCore.Semantic

/-- Run through quiescence or report the first uncommitted driver when the
delta limit is exhausted. A design settling exactly at the bound succeeds. -/
def run (checked : Concurrent.CheckedDesign) (limits : Limits := {}) : Result Trace := do
  let mut state ← start checked
  for _ in [:limits.maxDeltas] do
    if state.quiescent then return state.trace
    state ← step state
  if state.quiescent then return state.trace
  let some (index, _) := state.pending.minEntry?
    | errorAt {} .invalidCore "active simulation has no pending transaction"
  let target := checked.design.drivers[index]!.target.object
  let some signal := state.trace.signals.find? (·.object == target)
    | errorAt {} .invalidDriver "missing signal for pending transaction"
  let message := s!"delta limit {limits.maxDeltas} reached at 0 fs, pending signal {signal.path}"
  throw [{code := .deltaLimit, origin := signal.origin, path := signal.path, message}]

/-- Elaborate the selected top and simulate it with the same driver identities
and source locations as the checked hierarchy. -/
def runFiles (files : List SourceFile) (top : Concurrent.Top) (limits : Limits := {}) :
    Result Trace := do
  run (← Concurrent.elaborateFiles files top) limits

end LeanVHDL.Simulation
