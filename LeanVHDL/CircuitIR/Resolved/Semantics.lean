/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Model

/-!
# Interpretations of resolved signal equations

A circuit denotes simultaneous equations under fixed external inputs and
register contents. The same equations can be interpreted over IEEE scalar
values or another carrier, such as signal histories. Register sampling is
a separate operation on settled values.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore

/-- Operations needed to interpret expressions and combine sources.
Resolution receives the whole ordered list, including singleton lists. -/
structure Algebra (V : Type) where
  /-- Embed a VHDL logic literal. -/
  literal : Logic → V
  /-- Logical inversion. -/
  inv : V → V
  /-- Two-operand logical operation. -/
  binary : Op → V → V → V
  /-- Select the first alternative when the test equals the given level. -/
  select : V → Logic → V → V → V
  /-- Interpret one resolution boundary. -/
  resolve : List V → V

/-- Use the same embedded STD_LOGIC_1164 tables as event simulation. -/
def ieee : Algebra Logic where
  literal := id
  inv := Logic.not
  binary
    | .and => Logic.and
    | .or => Logic.or
    | .xor => Logic.xor
  select := fun c level a b => if c = level then a else b
  resolve := Logic.resolve

/-- Interpret a combinational expression against an observation. -/
def Term.eval (alg : Algebra V) (x : Values n V) : Term n → V
  | .literal v => alg.literal v
  | .read i => x i
  | .inv a => alg.inv (a.eval alg x)
  | .binary op a b => alg.binary op (a.eval alg x) (b.eval alg x)
  | .select c v a b => alg.select (c.eval alg x) v (a.eval alg x) (b.eval alg x)

/-- A register contributes its stored value for the entire settling step. -/
def Driver.value (alg : Algebra V) (x : Values n V) (storage : SourceId n → V)
    (d : Driver n) : V :=
  if d.register.isSome then storage d.id else d.data.eval alg x

/-- Combine internal drives with the external contribution only at a pad. -/
def Equation.eval (alg : Algebra V) (env : Environment n V) (storage : State n V)
    (x : Values n V) (i : Fin n) (eqn : Equation n) : V :=
  let sample := Driver.value alg x (storage i)
  match eqn with
  | .input => env.input i
  | .single d => sample d
  | .resolved ds => alg.resolve (ds.map sample)
  | .pad ds => alg.resolve (ds.map sample ++ (env.external i).toList)

/-- The schedule-independent meaning of a steady observation. -/
def Satisfies (g : Graph n) (alg : Algebra V) (env : Environment n V)
    (storage : State n V) (x : Values n V) : Prop :=
  ∀ i, x i = (g i).eval alg env storage x i

/-- A floating environment contributes no list element. This differs
from a connected driver that explicitly supplies Z. -/
theorem pad_absent (alg : Algebra V) (env : Environment n V) (s : State n V)
    (x : Values n V) (i : Fin n) (ds : List (Driver n)) (h : env.external i = none) :
    (Equation.pad ds).eval alg env s x i = (Equation.resolved ds).eval alg env s x i := by
  simp [Equation.eval, h]

/-- A lone IEEE driver is preserved even if it supplies a dash. -/
theorem singleton_ieee (env : Environment n Logic) (s : State n Logic)
    (x : Values n Logic) (i : Fin n) (d : Driver n) :
    (Equation.resolved [d]).eval ieee env s x i = d.value ieee x (s i) := rfl

/-- Expressions are insensitive to values outside their listed operands. -/
theorem Term.congr (alg : Algebra V) (x y : Values n V) (t : Term n)
    (h : ∀ i ∈ t.reads, x i = y i) : t.eval alg x = t.eval alg y := by
  induction t with
  | literal => rfl
  | read i => exact h i (by simp [reads])
  | inv a ih => simp only [eval, ih h]
  | binary op a b ha hb =>
    simp only [reads, List.mem_append] at h
    rw [eval, eval, ha (fun i hi => h i (.inl hi)), hb (fun i hi => h i (.inr hi))]
  | select c v a b hc ha hb =>
    simp only [reads, List.mem_append] at h
    rw [eval, eval, hc (fun i hi => h i (.inl (.inl hi))),
      ha (fun i hi => h i (.inl (.inr hi))), hb (fun i hi => h i (.inr hi))]

/-- Two observations agreeing on instantaneous dependencies give the
same result, irrespective of the carrier and resolution operation. -/
theorem Equation.congr (alg : Algebra V) (env : Environment n V) (s : State n V)
    (x y : Values n V) (i : Fin n) (e : Equation n)
    (h : ∀ j ∈ e.reads, x j = y j) :
    e.eval alg env s x i = e.eval alg env s y i := by
  have same (d : Driver n) (hd : d ∈ e.drivers) :
      d.value alg x (s i) = d.value alg y (s i) := by
    unfold Driver.value
    split
    · rfl
    · rename_i hn
      apply Term.congr
      exact fun j hj => h j (List.mem_flatMap.mpr ⟨d,hd,by simpa [Driver.reads, hn]⟩)
  cases e with
  | input => rfl
  | single d => exact same d (by simp [drivers])
  | resolved ds | pad ds =>
    have eq : ds.map (Driver.value alg x (s i)) = ds.map (Driver.value alg y (s i)) :=
      List.map_congr_left (fun d hd => same d hd)
    simp only [eval, eq]

end LeanVHDL.CircuitIR.Resolved
