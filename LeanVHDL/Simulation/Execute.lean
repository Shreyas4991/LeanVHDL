/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.Simulation.Process

/-!
# Resuming VHDL processes

A process runs until it reaches a wait. Its remaining instructions hold the
continuation of each enclosing branch, loop and procedure. Resumption uses
the latest signal snapshot and the local values saved at the wait.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value
open ResolvedCore.Semantic

/-- Move a loop parameter by one position in its declared direction. The caller
only advances when at least one further iteration lies in the range. -/
private def advance (v : Value) (direction : Direction) : Value :=
  match v with
  | .enumeration n => .enumeration (if direction == .to then n + 1 else n - 1)
  | .number n => .number (if direction == .to then n + 1 else n - 1)
  | _ => v

/-- Execute one activation. A zero timeout suspends until the next delta.
The budget also bounds loops and implicit process restarts without waits. -/
def ProcessState.resume (process : ProcessState) (snapshot : Snapshot)
    (scheduled : Pending) (budget : Nat) : Result (ProcessState × Pending) := do
  let now := snapshot.now.timeFs
  let mut rest := process.rest
  let mut locals := process.locals
  let mut pending := scheduled
  for _ in [:budget] do
    if rest.isEmpty then rest := process.body
    let inst :: tail := rest | break
    rest := tail
    match inst with
    | .assign schedule => pending ← schedule snapshot locals pending
    | .branch test yes no =>
      let chosen := if (← test snapshot locals) == boolValue true then yes else no
      rest := chosen ++ rest
    | .suspend sensitivity condition duration =>
      let wakeAt ← duration.mapM fun read => do return now + (← read snapshot locals)
      return ({process with rest, locals, sensitivity, condition, wakeAt}, pending)
    | .forLoop id bounds body =>
      let range ← bounds snapshot locals
      let some count := range.length
        | errorAt process.origin .typeMismatch "expected discrete loop bounds"
      if count > 0 then
        rest := .iteration id range.left range.direction count body :: rest
    | .iteration id value dir count body =>
      if count > 1 then
        rest := .iteration id (advance value dir) dir (count - 1) body :: rest
      rest := body ++ (.restore locals :: rest)
      locals := (id, value) :: locals
    | .repeatLoop test body =>
      if (← test.mapM (· snapshot locals)).getD (boolValue true) == boolValue true then
        rest := body ++ (inst :: rest)
    | .call inputs body =>
      let args ← inputs.mapM fun (id, read) => do return (id, ← read snapshot locals)
      rest := body ++ (.restore locals :: rest)
      locals := args ++ locals
    | .restore saved => locals := saved
  errorAt process.origin .executionLimit
    s!"process did not suspend within {budget} instructions at {now} fs"

end LeanVHDL.Simulation
