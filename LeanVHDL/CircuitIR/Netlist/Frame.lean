/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Expressions

/-!
# Branches and returns in a symbolic process activation

A branch can leave paths that have returned and paths that are still live.
The frame keeps the two snapshots separate until the subprogram completes.
Signal writes include a data expression and an independent enable per bit.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- A pending signal update at the end of one process activation. -/
structure Write (n : Nat) where
  /-- Index in the shared net catalogue. -/
  target : Fin n
  /-- Selected VHDL leaf on the left of the assignment. -/
  output : PortInfo
  /-- Data sampled when the write is enabled. -/
  data : Formula n
  /-- True exactly on paths that assign the target. -/
  enable : Formula n := .constant true
  /-- Preserve source timing on every possible path. -/
  assignments : List Assignment := []

/-- Pending signals, local variables and the return value on one control path. -/
structure Snapshot (n : Nat) where
  /-- Last pending assignment to each signal leaf. -/
  writes : List (Write n) := []
  /-- Local variables definitely assigned on entry to the next statement. -/
  locals : Locals n := []
  /-- A function return value, available only when all paths return. -/
  result : Option (List (Formula n)) := none

/-- Exited paths retain their values while the remaining paths continue. -/
structure Frame (n : Nat) extends Snapshot n where
  /-- Condition and final values of the paths which have already returned. -/
  exited : Option (Formula n × Snapshot n) := none

/-- Fold identical data arms and the common positive and negative enables. -/
def mux (c x y : Formula n) : Formula n :=
  if x == y then x else
  match x, y with
  | .constant true, .constant false => c
  | .constant false, .constant true => .not c
  | _, _ => .choose c x y

/-- Select the last data value and write enable independently. Missing
writes hold the old state and impose no constraint on the data input. -/
def combine (c : Formula n) (x : Write n) (other : Option (Write n)) : Write n :=
  match other with
  | none => {x with enable := mux c x.enable (.constant false)}
  | some y => Id.run do
    let sources := (x.assignments ++ y.assignments).eraseDups
    if let .read i _ := x.data then
      if i == x.target then
        return {y with enable := mux c (.constant false) y.enable, assignments := sources}
    if let .read i _ := y.data then
      if i == y.target then
        return {x with enable := mux c x.enable (.constant false), assignments := sources}
    let data := if x.data == y.data then x.data else Formula.choose c x.data y.data
    return {x with
      data, enable := mux c x.enable y.enable,
      assignments := sources}

/-- Join both continuations. A temporary is usable only if both arms
establish its value. This rules out hidden state in a local variable. -/
private def joinValues (c : Formula n) (yes no : Snapshot n) : Snapshot n := Id.run do
  let mut writes := yes.writes.map fun x =>
    combine c x (no.writes.find? (·.target == x.target))
  for y in no.writes do
    unless yes.writes.any (·.target == y.target) do
      writes := writes ++ [{y with enable := mux c (.constant false) y.enable}]
  let mut locals := []
  for (id,xs) in yes.locals do
    if let some ys := no.locals.lookup id then
      if xs.length == ys.length then
        let bits := xs.zipWith (fun x y => do pure (mux c (← x) (← y))) ys
        locals := (id,bits) :: locals
  let result := do
    let xs ← yes.result
    let ys ← no.result
    guard (xs.length == ys.length)
    pure (xs.zipWith (mux c) ys)
  return {writes, locals, result}

/-- The first return in source order has priority over all later returns. -/
def Frame.finish (frame : Frame n) : Snapshot n :=
  match frame.exited with
  | none => frame.toSnapshot
  | some (test,done) => joinValues test done frame.toSnapshot

/-- An arm that returns is removed from the live variable environment. -/
private def exitPath (frame : Frame n) : Option (Formula n × Snapshot n) :=
  if frame.result.isSome then some (.constant true, frame.finish) else frame.exited

/-- Merge branch outcomes independently of the paths still executing. -/
def merge (c : Formula n) (yes no : Frame n) : Frame n :=
  let exited := match exitPath yes, exitPath no with
    | none, none => none
    | some (a,x), none => some (mux c a (.constant false), x)
    | none, some (b,y) => some (mux c (.constant false) b, y)
    | some (a,x), some (b,y) => some (mux c a b, joinValues c x y)
  let live := if yes.result.isSome then no.toSnapshot else
    if no.result.isSome then yes.toSnapshot else joinValues c yes.toSnapshot no.toSnapshot
  if yes.result.isSome && no.result.isSome then
    {toSnapshot := joinValues c yes.finish no.finish}
  else {toSnapshot := live, exited}

/-- Combine returns recorded before a statement with returns inside it. -/
def Frame.resume (prior next : Frame n) : Frame n :=
  match prior.exited, next.exited with
  | none, _ => next
  | some done, none => {next with exited := some done}
  | some (c,x), some (d,y) =>
    {next with exited := some (.binary .or c d,joinValues c x y)}

end LeanVHDL.CircuitIR.Netlist.Lowering
