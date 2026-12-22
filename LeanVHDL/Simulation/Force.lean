/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Waveform

/-!
# Force and release assignments

A force samples its expression once and schedules a change for the next
signal update. A release removes the chosen override at that update.
Both operations address scalar signal slots. They leave each process's
driver and projected waveform intact, even across a suspended procedure.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Releases precede forces in the signal update rules of §14.7.3.
For repeated forces on the same side we retain the last value sampled. -/
private def combine (previous : Option ForceAction) (action : ForceAction) : Option ForceAction :=
  match previous, action with
  | some (.force _), .release => previous
  | _, _ => some action

/-- Merge a scalar change without disturbing a request for the opposite side. -/
private def schedule (batch : ForceBatch) (slot : Nat) (mode : PortMode)
    (action : ForceAction) : ForceBatch :=
  let old := batch.getD slot {}
  let change := if mode == .out then {old with driving := combine old.driving action}
    else {old with effective := combine old.effective action}
  batch.insert slot change

/-- Apply an override to the persistent table only when its mode was requested. -/
private def applyChange (values : Std.TreeMap Nat Value) (slot : Nat) :
    Option ForceAction → Std.TreeMap Nat Value
  | none => values
  | some .release => values.erase slot
  | some (.force value) => values.insert slot value

/-- Commit all requests simultaneously before computing either port direction. -/
def Forces.commit (forces : Forces) (batch : ForceBatch) : Forces := Id.run do
  let mut driving := forces.driving
  let mut effective := forces.effective
  for (slot, change) in batch do
    driving := applyChange driving slot change.driving
    effective := applyChange effective slot change.effective
  return {driving, effective}

namespace Compiler

/-- Check the actual selection as well as the formal declaration. A signal
parameter can hide a selection inside a whole-composite resolver. -/
private def checkGroup (design : Concurrent.Design) (selection : Concurrent.Selected)
    (origin : Origin) : Result Unit := do
  let mut remaining := 0
  for leaf in selection.leaves do
    if remaining > 0 then
      remaining := remaining - 1
      continue
    let some (_, group, path) := Concurrent.leafResolution design leaf | continue
    if group.components.isEmpty then continue
    if (leaf.path.drop path.length).any (· != 0) then
      errorAt origin .typeMismatch "force or release begins inside a resolved composite signal"
    remaining := Concurrent.leafCount design.limits.maxDepth group - 1
  if remaining != 0 then
    errorAt origin .typeMismatch "force or release ends inside a resolved composite signal"

/-- Bind the default mode in the declaring scope and select the actual
leaves at execution time. A release has no value expression. -/
def forceAssignment (compile : CompileOperand) (ctx : Context) (target : Expr)
    (explicit : Option PortMode) (value : Option Expr) : Compile Instruction := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let mode ← Behavior.forceMode library target explicit
  let select ← signalTarget (contents compile) ctx 1024 target
  let read ← value.mapM (compile ctx)
  return .assign fun snapshot locals => do
    let operand ← read.mapM (· snapshot locals)
    let selected ← select snapshot locals
    checkGroup design selected target.origin
    let actions ← match operand with
      | none => pure (List.replicate selected.leaves.length ForceAction.release)
      | some data => do
        let flat ← scalarValues library target [selected] data
        unless flat.size == selected.leaves.length do
          errorAt target.origin .invalidCore "force value does not cover the selected signal"
        pure (flat.toList.map ForceAction.force)
    let mut requests := (← get).requests
    for leaf in selected.leaves, action in actions do
      requests := schedule requests (ctx.kernel.slot leaf) mode action
    modify fun state => {state with requests}

end Compiler

end LeanVHDL.Simulation
