/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.CircuitIR.Basic

/-!
# Circuit behavior over time

`Circuit.denote` interprets a typed circuit as a relation between its input and output
histories. A primitive model supplies the behavior of each cell. Series composition shares
an intermediate history, and parallel composition combines independent interfaces.

The proofs establish composition laws, conditions for feed-forward circuits to admit
outputs, and the behavior of a register with initialized feedback.
-/

namespace LeanVHDL.CircuitIR
open Timing

abbrev PrimitiveModel (Primitive : Interface → Interface → Type 1) :=
  {I O : Interface} → Primitive I O → Behavior I.Bundle O.Bundle

def joinHistories {I J : Interface} (x : History I.Bundle) (y : History J.Bundle) :
    History (I.tensor J).Bundle := fun t => Interface.join (x t) (y t)

def parallel {I J O P : Interface} (first : Behavior I.Bundle O.Bundle)
    (second : Behavior J.Bundle P.Bundle) : Behavior (I.tensor J).Bundle (O.tensor P).Bundle :=
  fun x y => first (History.map Interface.left x) (History.map Interface.left y) ∧
    second (History.map Interface.right x) (History.map Interface.right y)

theorem parallel_receptive {I J O P : Interface}
    {first : Behavior I.Bundle O.Bundle} {second : Behavior J.Bundle P.Bundle}
    (h₁ : Behavior.Receptive first) (h₂ : Behavior.Receptive second) :
    Behavior.Receptive (parallel first second) := by
  intro x
  obtain ⟨left, hl⟩ := h₁ (History.map Interface.left x)
  obtain ⟨right, hr⟩ := h₂ (History.map Interface.right x)
  exact ⟨joinHistories left right, hl, hr⟩

def Circuit.denote {Primitive : Interface → Interface → Type 1} (model : PrimitiveModel Primitive) :
    {I O : Interface} → Circuit Primitive I O → Behavior I.Bundle O.Bundle
  | _, _, .wire wiring => Behavior.lift wiring.apply
  | _, _, .primitive cell => model cell
  | _, _, .comp first second => Behavior.comp (first.denote model) (second.denote model)
  | _, _, .tensor first second => parallel (first.denote model) (second.denote model)
  | _, _, .feedback initial delay body => fun x y =>
      ∃ state, body.denote model (joinHistories x (guardedDelay initial delay state))
        (joinHistories y state)
  | _, _, .named _ body => body.denote model

def Circuit.FeedForward {Primitive : Interface → Interface → Type 1} :
    {I O : Interface} → Circuit Primitive I O → Prop
  | _, _, .wire _ | _, _, .primitive _ => True
  | _, _, .comp first second | _, _, .tensor first second =>
      first.FeedForward ∧ second.FeedForward
  | _, _, .feedback .. => False
  | _, _, .named _ body => body.FeedForward

/-- Feed-forward composition preserves feasibility. Feedback requires its own
existence proof; a positive delay alone does not make arbitrary primitives feasible. -/
theorem Circuit.denote_receptive {Primitive : Interface → Interface → Type 1}
    (model : PrimitiveModel Primitive)
    (primitives : ∀ {I O} (cell : Primitive I O), Behavior.Receptive (model cell))
    {I O} (circuit : Circuit Primitive I O) (acyclic : circuit.FeedForward) :
    Behavior.Receptive (circuit.denote model) := by
  induction circuit with
  | wire wiring => exact Behavior.lift_receptive wiring.apply
  | primitive cell => exact primitives cell
  | comp first second h₁ h₂ => exact Behavior.comp_receptive (h₁ acyclic.1) (h₂ acyclic.2)
  | tensor first second h₁ h₂ => exact parallel_receptive (h₁ acyclic.1) (h₂ acyclic.2)
  | feedback => exact acyclic.elim
  | named info body ih => exact ih acyclic

theorem Circuit.denote_comp_assoc {Primitive : Interface → Interface → Type 1}
    (model : PrimitiveModel Primitive) {I J K O : Interface}
    (a : Circuit Primitive I J) (b : Circuit Primitive J K) (c : Circuit Primitive K O) :
    ((a.comp b).comp c).denote model = (a.comp (b.comp c)).denote model :=
  Behavior.comp_assoc _ _ _

@[simp] theorem Circuit.denote_identity {Primitive : Interface → Interface → Type 1}
    (model : PrimitiveModel Primitive) (I : Interface) :
    (Circuit.wire (Wiring.identity I) : Circuit Primitive I I).denote model =
      Behavior.identity := rfl

/-- The interchange law: independent parallel paths retain independent witnesses. -/
theorem parallel_comp {I J K L O P : Interface}
    (a : Behavior I.Bundle J.Bundle) (b : Behavior K.Bundle L.Bundle)
    (c : Behavior J.Bundle O.Bundle) (d : Behavior L.Bundle P.Bundle) :
    Behavior.comp (parallel a b) (parallel c d) =
      parallel (Behavior.comp a c) (Behavior.comp b d) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨middle, ⟨ha, hb⟩, hc, hd⟩
    exact ⟨⟨_, ha, hc⟩, ⟨_, hb, hd⟩⟩
  · rintro ⟨⟨left, ha, hc⟩, ⟨right, hb, hd⟩⟩
    refine ⟨joinHistories left right, ?_, ?_⟩
    · exact ⟨ha, hb⟩
    · exact ⟨hc, hd⟩

/-- A concrete feedback example with existence and a unique observable output.
Positive latency alone is not used as a blanket well-posedness claim for arbitrary relations. -/
theorem register_denote_iff {Primitive : Interface → Interface → Type 1}
    (model : PrimitiveModel Primitive) (I : Interface)
    (initial : History I.Bundle) (delay : PositiveDelay)
    (x y : History I.Bundle) :
    (Circuit.feedback initial delay (.wire (Wiring.swap I I)) : Circuit Primitive I I).denote
      model x y ↔
      y = guardedDelay initial delay x := by
  constructor
  · rintro ⟨state, h⟩
    have hstate : state = x := by
      funext t port
      exact congrArg (fun history => history t (Sum.inr port)) h
    subst state
    funext t port
    exact congrArg (fun history => history t (Sum.inl port)) h
  · rintro rfl
    refine ⟨x, ?_⟩
    funext t port
    cases port <;> rfl

end LeanVHDL.CircuitIR
