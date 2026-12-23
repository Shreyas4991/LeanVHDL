/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Assignments

/-!
# Storage for process variables

At entry each variable reads a private set of wires. Assignment replaces
these expressions immediately. Only entry wires still needed by an observable
write or its transitive dependencies become storage. A fully overwritten
temporary therefore adds no registers and no reset requirements.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- Local variable bindings and their pre-activation wire identities. -/
structure ProcessLocals (n : Nat) where
  /-- Declaration identity and initial wire order within each object. -/
  objects : List (DeclId × List (Fin n × PortInfo)) := []
  /-- All lanes of each enumeration represent a single logical state. -/
  states : List (List (Fin n)) := []

/-- Collect only the process instance's variables, excluding subprogram locals. -/
def processLocals (ctx : Context n) : Result (ProcessLocals n) := do
  let d := ctx.checked.design
  let mut objects := []
  let mut groups := []
  for id in d.instances[ctx.owner.index]!.objects do
    let obj := d.objects[id.index]!
    if obj.class_ != .variable then continue
    let wires ← ctx.wires (← Concurrent.objectLeaves d id)
    objects := (obj.declaration, wires) :: objects
    if (states d.program.behavior.library obj.subtype.type.template).isSome then
      groups := wires.map Prod.fst :: groups
  return {objects, states := groups}

/-- Each activation starts from stored values, including in the reset arm. -/
def ProcessLocals.entry (vars : ProcessLocals n) : Frame n :=
  {locals := vars.objects.map fun (id,wires) =>
    (id,wires.map fun (pin,info) => some (.read pin info))}

/-- Move explicit holds to the enable input before checking latch feedback. -/
private def splitHold (pin : Fin n) (info : PortInfo) : Formula n → Write n
  | .read i src =>
    {target := pin, output := info, data := .read i src, enable := .constant (i != pin)}
  | .choose c x y => combine c (splitHold pin info x) (some (splitHold pin info y))
  | data => {target := pin, output := info, data}

/-- Pair each final slot with the same physical lane it read on entry. -/
private def ProcessLocals.updates (vars : ProcessLocals n) (frame : Frame n) :
    Result (List (Write n)) := do
  let mut writes := []
  for (id,wires) in vars.objects do
    let some slots := frame.locals.lookup id | fail "missing process variable"
    unless slots.length == wires.length do fail "process variable width changed"
    for (pin,info) in wires, slot in slots do
      let some data := slot | fail "undefined process variable" info.origin
      writes := splitHold pin info data :: writes
  return writes.reverse

/-- Signals are observable roots. Follow stored-variable dependencies across
as many cycles as there are candidates to retain pipelines of arbitrary depth. -/
private def livePins (groups : List (List (Fin n))) (roots candidates : List (Write n)) : List (Fin n) := Id.run do
  let deps := fun (w : Write n) => w.data.dependencies ++ w.enable.dependencies
  let mut pins := (roots.flatMap deps).eraseDups
  for _ in [:candidates.length] do
    let old := pins
    for group in groups do
      if group.any pins.contains then pins := (group ++ pins).eraseDups
    for w in candidates do
      if pins.contains w.target then
        for pin in deps w do
          unless pins.contains pin do pins := pin :: pins
    if pins.length == old.length then break
  return pins

/-- Preserve only the variable lanes read across activations. Variables
without a reset assignment hold while the reset arm is executing. -/
def ProcessLocals.retain (vars : ProcessLocals n) (frame : Frame n) (rst : Option (Frame n)) :
    Result (Frame n × Option (Frame n)) := do
  if vars.objects.isEmpty then return (frame,rst)
  let data ← vars.updates frame
  let resets ← match rst with
    | none => pure []
    | some r => do pure ((← vars.updates r).filter (·.enable != .constant false))
  let roots := frame.writes ++ rst.toList.flatMap (·.writes)
  let pins := livePins vars.states roots (data ++ resets)
  let keep := fun (w : Write n) => pins.contains w.target
  return ({frame with writes := frame.writes ++ data.filter keep},
    rst.map fun r => {r with writes := r.writes ++ resets.filter keep})

end LeanVHDL.CircuitIR.Netlist.Lowering
