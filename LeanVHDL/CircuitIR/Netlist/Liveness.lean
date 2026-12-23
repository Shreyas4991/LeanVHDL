/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Specialize

/-!
# Correctness of removing unobserved equations

Two samples that agree on a formula's input nets give the same output,
even with unknown pins. Applied over a gate schedule, this shows precisely
when filtering out drivers is sound. Every retained driver must read only
retained nets, including any external inputs and state bits it needs.
-/

namespace LeanVHDL.CircuitIR.Netlist

open Formula (Bit)

/-- Sampling depends only on the wires in the formula's dependency list. -/
theorem Formula.sample_congr (x : Formula n) (a b : Array Bit)
    (same : ∀ i ∈ x.dependencies, a[i.val]? = b[i.val]?) :
    sample a x = sample b x := by
  induction x with
  | constant => rfl
  | read i _ => simp [sample, same i (by simp [dependencies])]
  | not x ih => simp only [sample, ih same]
  | binary op x y hx hy =>
    have ex := hx fun i hi => same i (by simp [dependencies, hi])
    have ey := hy fun i hi => same i (by simp [dependencies, hi])
    simp only [sample, ex, ey]
  | choose c x y hc hx hy =>
    have ec := hc fun i hi => same i (by simp [dependencies, hi])
    have ex := hx fun i hi => same i (by simp [dependencies, hi])
    have ey := hy fun i hi => same i (by simp [dependencies, hi])
    simp only [sample, ec, ex, ey]
  | word spec k m args ih =>
    have eq (j : Fin m) : sample a (args j) = sample b (args j) := by
      apply ih j
      intro i hi
      apply same
      exact List.mem_flatMap.mpr ⟨j, by simp, hi⟩
    simp only [sample, eq]

namespace Optimization

/-- A live set is closed if every retained equation can still read its operands. -/
def Closed (live : Std.HashSet Nat) (gates : List (Gate n)) : Prop :=
  ∀ g ∈ gates, live.contains g.target.val = true →
    ∀ i ∈ g.expression.dependencies, live.contains i.val = true

/-- Apply a driver to the current sample in the order used by the machine. -/
def step (pins : Array Bit) (g : Gate n) : Array Bit :=
  pins.set! g.target.val (Formula.sample pins g.expression)

/-- Agreement permits deleted equations to leave arbitrary values in dead slots. -/
private def Agree (live : Std.HashSet Nat) (a b : Array Bit) : Prop :=
  a.size = b.size ∧ ∀ i : Nat, live.contains i = true → a[i]? = b[i]?

/-- A retained driver updates both samples with equal values. -/
private theorem update (g : Gate n) (live : Std.HashSet Nat) (a b : Array Bit)
    (inputs : ∀ i ∈ g.expression.dependencies, live.contains i.val = true)
    (h : Agree live a b) : Agree live (step a g) (step b g) := by
  have eq := g.expression.sample_congr a b fun i hi => h.2 _ (inputs i hi)
  constructor
  · simp [step, h.1]
  · intro i hi
    simp only [step, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, eq, h.1, h.2 i hi]

/-- A deleted driver writes only a slot outside the live set. -/
private theorem skip (g : Gate n) (live : Std.HashSet Nat) (a b : Array Bit)
    (dead : live.contains g.target.val = false)
    (h : Agree live a b) : Agree live (step a g) b := by
  constructor
  · simp [step, h.1]
  · intro i hi
    have ne : g.target.val ≠ i := by
      intro eq
      rw [← eq, dead] at hi
      contradiction
    simp [step, ne, h.2 i hi]

/-- Induction across the original and filtered schedules. -/
private theorem sweep (live : Std.HashSet Nat) (gates : List (Gate n))
    (closed : Closed live gates) (a b : Array Bit) (h : Agree live a b) :
    Agree live (gates.foldl step a)
      ((gates.filter fun g => live.contains g.target.val).foldl step b) := by
  induction gates generalizing a b with
  | nil => exact h
  | cons g rest ih =>
    have tail : Closed live rest := fun k hk => closed k (by simp [hk])
    cases hm : live.contains g.target.val with
    | false =>
      simp only [List.foldl_cons, List.filter_cons, hm, Bool.false_eq_true, ite_false]
      exact ih tail _ _ (skip g live a b hm h)
    | true =>
      simp only [List.foldl_cons, List.filter_cons, hm, ite_true]
      exact ih tail _ _ (update g live a b (closed g (by simp) hm) h)

/-- Pruning preserves every observation in a dependency-closed live set.
The statement applies to the specialized schedule before partitioning. -/
theorem prune_eq (live : Std.HashSet Nat) (gates : List (Gate n))
    (closed : Closed live gates) (pins : Array Bit) (i : Nat) (hi : live.contains i = true) :
    (gates.foldl step pins)[i]? =
      ((gates.filter fun g => live.contains g.target.val).foldl step pins)[i]? :=
  (sweep live gates closed pins pins ⟨rfl, fun _ _ => rfl⟩).2 i hi

end Optimization
end LeanVHDL.CircuitIR.Netlist
