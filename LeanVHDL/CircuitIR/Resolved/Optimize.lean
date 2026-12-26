/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Semantics

/-!
# Simplification of resolved driver expressions

Fold literal logic using the IEEE tables. A selector with identical arms
can also disappear. Each rewrite preserves all nine levels for every
valuation. The pass never merges sources or removes an assignment.
-/

namespace LeanVHDL.CircuitIR.Resolved.Term

open ResolvedCore

/-- Literal operations can yield an unknown. Retain the operation when
its value cannot be emitted as an ordinary hardware constant. -/
private def constant (v : Logic) (fallback : Term n) : Term n :=
  if v == .zero || v == .one then .literal v else fallback

/-- Preserve nonliteral inversion, including two successive inversions. -/
private def invert (x : Term n) : Term n :=
  match x with
  | .literal v => constant (ieee.inv v) (.inv x)
  | _ => .inv x

/-- A Boolean identity such as AND with one is invalid for weak drives. -/
private def combine (op : Op) (a b : Term n) : Term n :=
  match a, b with
  | .literal u1, .literal u2 => constant (ieee.binary op u1 u2) (.binary op a b)
  | _, _ => .binary op a b

/-- Drop a selector only for a fixed test or structurally identical arms. -/
private def choose (test : Term n) (v : Logic) (a b : Term n) : Term n :=
  if a = b then a else
    match test with
    | .literal level => if level = v then a else b
    | _ => .select test v a b

/-- Simplify within a driver, leaving all wire and register boundaries intact. -/
def simplify : Term n → Term n
  | .inv x => invert x.simplify
  | .binary op a b => combine op a.simplify b.simplify
  | .select c v a b => choose c.simplify v a.simplify b.simplify
  | x => x

private theorem invert_eq (x : Term n) (pins : Values n Logic) :
    (invert x).eval ieee pins = ieee.inv (x.eval ieee pins) := by
  unfold invert
  split
  · unfold constant
    split <;> rfl
  · rfl

private theorem combine_eq (op : Op) (a b : Term n) (pins : Values n Logic) :
    (combine op a b).eval ieee pins = ieee.binary op (a.eval ieee pins) (b.eval ieee pins) := by
  unfold combine
  split
  · unfold constant
    split <;> rfl
  · rfl

private theorem choose_eq (test a b : Term n) (v : Logic) (pins : Values n Logic) :
    (choose test v a b).eval ieee pins =
      ieee.select (test.eval ieee pins) v (a.eval ieee pins) (b.eval ieee pins) := by
  unfold choose
  split
  · subst b
    simp [ieee]
  · split
    · split <;> simp_all [eval, ieee]
    · rfl

/-- No assumption about strength, contention or initialization is needed. -/
theorem eval_simplify (x : Term n) (pins : Values n Logic) :
    x.simplify.eval ieee pins = x.eval ieee pins := by
  induction x <;> simp only [simplify, eval, invert_eq, combine_eq, choose_eq, *]

end LeanVHDL.CircuitIR.Resolved.Term
