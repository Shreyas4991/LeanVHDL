/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Semantics

/-!
# Checking and executing a settling order

A checked schedule writes every signal exactly once after its instantaneous
dependencies. The proofs show that execution satisfies all equations and
that every solution is equal to that execution. Neither proof depends on
IEEE logic, the initial scratch values or a particular sorting algorithm.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore

/-- Check both source identity and a topological ordering. The last
step checks coverage, so omitting a disconnected net is also invalid. -/
def validOrder (g : Graph n) (seen : List (Fin n)) : List (Fin n) → Bool
  | [] => (List.finRange n).all (fun i => decide (i ∈ seen))
  | i :: rest =>
    decide (i ∉ seen) && decide ((g i).drivers.map (·.id)).Nodup &&
      (g i).reads.all (fun j => decide (j ∈ seen)) && validOrder g (i :: seen) rest

/-- An executable witness of acyclicity for the instantaneous equations. -/
structure Checked (g : Graph n) where
  /-- All net indices in evaluation order. -/
  order : List (Fin n)
  /-- Dependencies, unique sources and coverage checked on the actual graph. -/
  valid : validOrder g [] order = true

/-- Find a stable ordering in declaration order. The independent checker
also rejects duplicate contributions from the same source. -/
def check (g : Graph n) : Except String (Checked g) := do
  let mut pending := List.finRange n
  let mut seen := []
  for _ in [:n] do
    let some i := pending.find? (fun i => (g i).reads.all seen.contains)
      | throw "combinational cycle in resolved circuit"
    seen := i :: seen
    pending := pending.erase i
  if h : validOrder g [] seen.reverse = true then return ⟨_,h⟩
  throw "invalid resolved schedule or duplicate source identity"

variable (g : Graph n) (alg : Algebra V) (env : Environment n V) (s : State n V)

/-- Update one observation in the supplied environment. -/
private def step (x : Values n V) (i : Fin n) : Values n V :=
  let value := (g i).eval alg env s x i
  fun j => if j = i then value else x j

/-- The executable update stores the result once, including on nets
with several consumers. A function-valued accumulator can recompute it. -/
private def write (xs : Vector V n) (i : Fin n) : Vector V n :=
  xs.set i.val ((g i).eval alg env s xs.get i)

/-- The array implementation and the functional update agree at every index. -/
private theorem fold_get (order : List (Fin n)) (xs : Vector V n) :
    (order.foldl (write g alg env s) xs).get =
      order.foldl (step g alg env s) xs.get := by
  induction order generalizing xs with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons, ih]
    congr 1
    funext j
    change (write g alg env s xs i)[j.val] = _
    rw [write, Vector.getElem_set]
    simp [step, Fin.ext_iff, eq_comm]
    rfl

/-- Materialize all equations in dependency order for repeated lookups. -/
def Checked.snapshot {g : Graph n} (order : Checked g) (alg : Algebra V)
    (env : Environment n V) (s : State n V) : Vector V n :=
  order.order.foldl (write g alg env s) (Vector.replicate n (alg.literal .u))

/-- The values computed by the checked schedule, indexed by signal. -/
def Checked.settle {g : Graph n} (order : Checked g) (alg : Algebra V)
    (env : Environment n V) (s : State n V) : Values n V :=
  (order.snapshot alg env s).get

private theorem complete (seen : List (Fin n)) (h : validOrder g seen [] = true)
    (i : Fin n) : i ∈ seen := by
  simpa using List.all_eq_true.mp h i (List.mem_finRange i)

/-- Previously settled equations stay true because all of their arguments
are in the already settled prefix. -/
private theorem sound (rest seen : List (Fin n)) (x : Values n V)
    (h : validOrder g seen rest = true)
    (fixed : ∀ i ∈ seen, x i = (g i).eval alg env s x i)
    (closed : ∀ i ∈ seen, ∀ j ∈ (g i).reads, j ∈ seen) :
    Satisfies g alg env s (rest.foldl (step g alg env s) x) := by
  induction rest generalizing seen x with
  | nil => exact fun i => fixed i (complete g seen h i)
  | cons i rest ih =>
    simp only [validOrder, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨fresh,_⟩,deps⟩,next⟩ := h
    let y := step g alg env s x i
    have old (j : Fin n) (hj : j ∈ seen) : y j = x j := by
      have ne : j ≠ i := fun e => fresh (e ▸ hj)
      simp [y, step, ne]
    have prior (j : Fin n) (hj : j ∈ i :: seen) : ∀ k ∈ (g j).reads, k ∈ seen := by
      rcases List.mem_cons.mp hj with rfl | hj
      · exact deps
      · exact closed j hj
    apply ih (i :: seen) y next
    · intro j hj
      rw [Equation.congr alg env s y x j (g j) (fun k hk => old k (prior j hj k hk))]
      rcases List.mem_cons.mp hj with rfl | hj
      · simp [y, step]
      · exact (old j hj).trans (fixed j hj)
    · exact fun j hj k hk => List.mem_cons_of_mem _ (prior j hj k hk)

/-- Any solution agrees with the accumulated prefix, starting with the
empty prefix and ending with the entire net family. -/
private theorem determined (rest seen : List (Fin n)) (x y : Values n V)
    (h : validOrder g seen rest = true) (solution : Satisfies g alg env s y)
    (same : ∀ i ∈ seen, x i = y i) : rest.foldl (step g alg env s) x = y := by
  induction rest generalizing seen x with
  | nil => exact funext fun i => same i (complete g seen h i)
  | cons i rest ih =>
    simp only [validOrder, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨fresh,_⟩,deps⟩,next⟩ := h
    apply ih (i :: seen) _ next
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · simp only [step, ite_true]
      exact (Equation.congr alg env s x y _ _ (fun k hk => same k (deps k hk))).trans
        (solution _).symm
    · have ne : j ≠ i := fun e => fresh (e ▸ hj)
      simpa [step, ne] using same j hj

/-- A steady observation satisfies the simultaneous equations exactly
when it is the one computed by the checked schedule. -/
theorem Checked.satisfies_iff {g : Graph n} (o : Checked g) (x : Values n V) :
    Satisfies g alg env s x ↔ o.settle alg env s = x := by
  unfold Checked.settle Checked.snapshot
  rw [fold_get]
  constructor
  · intro hx
    exact determined g alg env s o.order [] _ x o.valid hx (by simp)
  · rintro rfl
    exact sound g alg env s o.order [] _ o.valid (by simp) (by simp)

/-- The chosen order has no observable effect on the settled values. -/
theorem Checked.independent {g : Graph n} (a b : Checked g) :
    a.settle alg env s = b.settle alg env s :=
  (a.satisfies_iff alg env s _).mp ((b.satisfies_iff alg env s _).mpr rfl)

end LeanVHDL.CircuitIR.Resolved
