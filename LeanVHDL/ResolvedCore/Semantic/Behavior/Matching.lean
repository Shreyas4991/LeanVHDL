/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.ResolvedCore.Semantic.Behavior.Model
import LeanVHDL.ResolvedCore.Semantic.Eval

/-!
# Matching cases and selected assignments

Each choice denotes a Cartesian product of small sets of enumeration
positions. These sets come from the predefined equality table, independently
of visible overloads. Checking disjointness and counting the covered values
requires no enumeration of the selector's array domain.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Behavior.Matching

/-- Per-position sets of accepted BIT or STD_ULOGIC enumeration positions. -/
abbrev Pattern := List (List Nat)

/-- Checked alternatives in source order. A missing list denotes OTHERS.
An empty list is different, for example when a choice is a null range. -/
structure Plan where
  /-- The scalar element type, including for user-defined vectors. -/
  element : TypeId
  /-- A lone OTHERS choice permits a dynamically sized vector. -/
  width : Option Nat
  /-- One list of disjoint patterns per alternative. -/
  arms : List (Option (List Pattern))

/-- Preserve positional order even for descending and null vectors. -/
private def positions (value : Value) : List Value :=
  match value with
  | .array xs => xs
  | v => [v]

/-- Selector errors precede dispatch, even if OTHERS is the only arm. -/
def Plan.check (plan : Plan) (value : Value) (origin : Origin) : Result Unit := do
  let elements := positions value
  if plan.element == Builtin.logic && elements.contains (.enumeration Logic.dc.index) then
    errorAt origin .invalidLiteral "matching selector contains '-'"
  if plan.width.any (· != elements.length) then
    errorAt origin .typeMismatch "matching selector and choice lengths differ"

/-- Match the checked selector against one alternative. -/
def accepts (arm : Option (List Pattern)) (value : Value) : Bool :=
  match arm with
  | none => true
  | some patterns => patterns.any fun p =>
    (p.zip (positions value)).all fun (cell, v) =>
      match v with
      | .enumeration n => cell.contains n
      | _ => false

/-- Restrict static subtypes before testing choice coverage (§10.9). -/
private def domain (library : Library) (selector : Expr) : Result (TypeId × List Nat × Option Nat) := do
  let parent := selector.subtype.bind (library.subtypes[·.index]?)
  let (element, constraint, width) ← match (library.types[selector.type.index]?).map NominalType.shape with
    | some (.array [_] sid) => do
      let some item := library.subtypes[sid.index]? | errorAt selector.origin .invalidCore "missing array element"
      let width := match parent.map (·.constraint) with
        | some (.array [some r]) => rangeLength library r
        | _ => none
      pure (item.base, some item, width)
    | _ => pure (selector.type, parent, some 1)
  unless element == Builtin.logic || element == Builtin.bit do
    errorAt selector.origin .typeMismatch "matching requires BIT, STD_ULOGIC or a one-dimensional array of either"
  let size := if element == Builtin.logic then Logic.dc.index else 2
  let allowed := (List.range size).filter fun n =>
    constraint.all fun s => valueFits library s (.enumeration n)
  return (element, allowed, width)

/-- Expand only a scalar range, bounded by the nine predefined logic states. -/
private def values (library : Library) (choice : Choice) (origin : Origin) : Result (List Value) := do
  match choice with
  | .value expr =>
    let some v := staticValue library expr | errorAt expr.origin .typeMismatch "matching choice must be locally static"
    return [v]
  | .range r =>
    let some (.enumeration a) := staticValue library r.left
      | errorAt r.left.origin .typeMismatch "matching range must be locally static"
    let some (.enumeration b) := staticValue library r.right
      | errorAt r.right.origin .typeMismatch "matching range must be locally static"
    let (lo, hi) := if r.direction == .to then (a,b) else (b,a)
    return ((List.range (hi + 1)).drop lo).map Value.enumeration
  | _ => errorAt origin .typeMismatch "invalid matching choice"

/-- Only a definite '1' represents a value. Weak levels match strong ones. -/
private def cell (element : TypeId) (allowed : List Nat) (v : Value) : List Nat :=
  let one := if element == Builtin.bit then 1 else Logic.one.index
  allowed.filter fun n =>
    IEEE.matching "?=" element [.enumeration n, v] == some (.enumeration one, none)

/-- Two products intersect exactly when every corresponding pair intersects. -/
private def overlap (a b : Pattern) : Bool :=
  (a.zip b).all fun (x,y) => x.any (y.contains ·)

/-- Check the static choice rules and construct the dispatch table shared by
simulation, elaboration-time functions and synthesis. -/
def compile (library : Library) (selector : Expr) (arms : List Alternative) : Result Plan := do
  let (element, allowed, size) ← domain library selector
  let mut width := size
  let mut seen := []
  let mut result := []
  let mut others := false
  for arm in arms, i in [:arms.length] do
    if arm.choices.contains .others then
      unless i + 1 == arms.length && arm.choices.length == 1 do
        errorAt selector.origin .typeMismatch "others must occur alone in the final case alternative"
      others := true
      result := none :: result
      continue
    let mut patterns := []
    for choice in arm.choices do
      for value in ← values library choice selector.origin do
        let p := (positions value).map (cell element allowed)
        if width.any (· != p.length) then
          errorAt selector.origin .typeMismatch "matching selector and choice lengths differ"
        width := some p.length
        if p.any List.isEmpty then
          errorAt selector.origin .typeMismatch "matching choice represents no legal selector value"
        if seen.any (overlap p) then
          errorAt selector.origin .typeMismatch "overlapping matching choices"
        seen := p :: seen
        patterns := p :: patterns
    result := some patterns :: result
  unless others do
    let count := seen.foldl (fun n p => n + p.foldl (fun m xs => m * xs.length) 1) 0
    unless count == allowed.length ^ width.getD 1 do
      errorAt selector.origin .typeMismatch "matching alternatives do not cover the selector domain"
  return {element, width, arms := result.reverse}

end LeanVHDL.ResolvedCore.Semantic.Behavior.Matching
