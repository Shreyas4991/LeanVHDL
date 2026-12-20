/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

module

public import LeanVHDL.Timing.History

/-!
# Timing behavior and contracts

A `Behavior` relates input histories to the output histories a component permits. The module
defines serial and parallel composition and proves how refinement, causality and the
existence of outputs interact with composition.

`Implements` requires an output for every input satisfying the assumptions, and requires
every such execution to meet the guarantee.
-/

@[expose] public section

namespace LeanVHDL.Timing

/-- A set of permitted input/output histories, including nondeterministic timing. -/
abbrev Behavior (A B : Type) := History A → History B → Prop

namespace Behavior

def identity : Behavior A A := fun x y => y = x
def lift (f : A → B) : Behavior A B := fun x y => y = History.map f x
def comp (first : Behavior A B) (second : Behavior B C) : Behavior A C :=
  fun x z => ∃ y, first x y ∧ second y z
def tensor (first : Behavior A B) (second : Behavior C D) : Behavior (A × C) (B × D) :=
  fun x y => first (History.map Prod.fst x) (History.map Prod.fst y) ∧
    second (History.map Prod.snd x) (History.map Prod.snd y)

def Refines (implementation specification : Behavior A B) : Prop :=
  ∀ x y, implementation x y → specification x y

def Receptive (relation : Behavior A B) : Prop := ∀ x, ∃ y, relation x y

theorem lift_receptive (f : A → B) : Receptive (lift f) :=
  fun x => ⟨History.map f x, rfl⟩

/-- Prefix extension for nondeterministic behaviors. -/
def Causal (relation : Behavior A B) : Prop :=
  ∀ t x x' y, History.AgreeThrough x x' t → relation x y →
    ∃ y', relation x' y' ∧ History.AgreeThrough y y' t

theorem comp_assoc (r : Behavior A B) (s : Behavior B C) (u : Behavior C D) :
    comp (comp r s) u = comp r (comp s u) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z, ⟨w, hr, hs⟩, hu⟩
    exact ⟨w, hr, z, hs, hu⟩
  · rintro ⟨w, hr, z, hs, hu⟩
    exact ⟨z, ⟨w, hr, hs⟩, hu⟩

@[simp] theorem identity_comp (r : Behavior A B) : comp identity r = r := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z, rfl, h⟩; exact h
  · intro h; exact ⟨x, rfl, h⟩

@[simp] theorem comp_identity (r : Behavior A B) : comp r identity = r := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z, h, rfl⟩; exact h
  · intro h; exact ⟨y, h, rfl⟩

theorem comp_refines {r r' : Behavior A B} {s s' : Behavior B C}
    (hr : Refines r r') (hs : Refines s s') : Refines (comp r s) (comp r' s') := by
  rintro x z ⟨y, h₁, h₂⟩
  exact ⟨y, hr _ _ h₁, hs _ _ h₂⟩

theorem tensor_refines {r r' : Behavior A B} {s s' : Behavior C D}
    (hr : Refines r r') (hs : Refines s s') : Refines (tensor r s) (tensor r' s') := by
  rintro x y ⟨h₁, h₂⟩
  exact ⟨hr _ _ h₁, hs _ _ h₂⟩

theorem comp_receptive {r : Behavior A B} {s : Behavior B C}
    (hr : Receptive r) (hs : Receptive s) : Receptive (comp r s) := by
  intro x
  obtain ⟨y, h₁⟩ := hr x
  obtain ⟨z, h₂⟩ := hs y
  exact ⟨z, y, h₁, h₂⟩

theorem comp_causal {r : Behavior A B} {s : Behavior B C}
    (hr : Causal r) (hs : Causal s) : Causal (comp r s) := by
  rintro t x x' z hx ⟨y, h₁, h₂⟩
  obtain ⟨y', hy', hy⟩ := hr t x x' y hx h₁
  obtain ⟨z', hz', hz⟩ := hs t y y' z hy h₂
  exact ⟨z', ⟨y', hy', hz'⟩, hz⟩

end Behavior

structure Contract (A B : Type) where
  assume : History A → Prop
  guarantee : Behavior A B

/-- Feasibility is required: an empty implementation cannot prove a timing
guarantee merely because all its executions satisfy it vacuously. -/
structure Implements (relation : Behavior A B) (contract : Contract A B) : Prop where
  feasible : ∀ x, contract.assume x → ∃ y, relation x y
  correct : ∀ x y, contract.assume x → relation x y → contract.guarantee x y

theorem Implements.of_refines {r s : Behavior A B} {contract : Contract A B}
    (h : Implements s contract) (refinement : Behavior.Refines r s)
    (feasible : ∀ x, contract.assume x → ∃ y, r x y) : Implements r contract :=
  ⟨feasible, fun x y hx hr => h.correct x y hx (refinement x y hr)⟩

end LeanVHDL.Timing
