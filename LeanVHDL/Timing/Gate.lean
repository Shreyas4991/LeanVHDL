/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.CircuitIR.Basic

/-!
# Timing contracts for combinational gates

A combinational gate combines a logic function with a delay window for each input and output
pair. Two contracts describe how these windows constrain the output history.

The sampled contract allows each output to use input samples from its delay windows. The
settling contract specifies the output once the inputs have been stable long enough. The
module proves that sampling implies settling and that both contracts admit outputs for every
input history.
-/

namespace LeanVHDL.Timing
open CircuitIR

/-- Every input/output port pair has its own bounds; names and source metadata
remain on the interfaces and on the component. No delays are inferred from VHDL AFTER. -/
structure Combinational (I O : Interface) where
  info : ComponentInfo
  logic : I.Bundle → O.Bundle
  delay : I.Port → O.Port → DelayWindow

namespace Combinational

/-- A nondeterministic sampled/transport-style contract. This is a physical-model
assumption, not the semantics of arbitrary VHDL inertial assignments. -/
def sampled (gate : Combinational I O) : Behavior I.Bundle O.Bundle :=
  fun x y => ∀ t output, ∃ sample : I.Port → Time,
    (∀ input, (gate.delay input output).Samples t (sample input)) ∧
    y t output = gate.logic (fun input => x (sample input) input) output

/-- A weaker stable-input settling contract. It permits short-pulse rejection
and unconstrained transient behavior; it promises no edge count or pulse width. -/
def settling (gate : Combinational I O) : Behavior I.Bundle O.Bundle :=
  fun x y => ∀ t output values,
    (∀ input, History.StableOn (fun s => x s input) (values input)
      (t - (gate.delay input output).latest) t) →
    y t output = gate.logic values output

theorem sampled_receptive (gate : Combinational I O) : Behavior.Receptive gate.sampled := by
  intro x
  refine ⟨fun t output =>
    gate.logic (fun input => x (t - (gate.delay input output).earliest) input) output, ?_⟩
  intro t output
  refine ⟨fun input => t - (gate.delay input output).earliest, ?_, rfl⟩
  intro input
  have := (gate.delay input output).ordered
  constructor <;> dsimp [DelayWindow.Samples] <;> linarith

theorem sampled_at (gate : Combinational I O) {x : History I.Bundle} {y : History O.Bundle}
    (h : gate.sampled x y) (t : Time) (output : O.Port) (values : I.Bundle)
    (stable : ∀ input s, (gate.delay input output).Samples t s → x s input = values input) :
    y t output = gate.logic values output := by
  obtain ⟨sample, bounds, result⟩ := h t output
  rw [result]
  have values_equal : (fun input => x (sample input) input) = values :=
    funext (fun input => stable input _ (bounds input))
  rw [values_equal]

theorem sampled_refines_settling (gate : Combinational I O) :
    Behavior.Refines gate.sampled gate.settling := by
  intro x y h t output values stable
  apply gate.sampled_at h t output values
  intro input s hs
  exact stable input s hs.1 (DelayWindow.sample_not_future hs)

/-- Per-port valid intervals propagate by adding maximum delay to their left
endpoints and minimum delay to their right endpoints, then intersecting. -/
theorem sampled_stable_interval (gate : Combinational I O)
    {x : History I.Bundle} {y : History O.Bundle} (h : gate.sampled x y)
    (values : I.Bundle) (first last : I.Port → Time)
    (stable : ∀ input, History.StableOn (fun t => x t input) (values input)
      (first input) (last input))
    (output : O.Port) (beginning ending : Time)
    (lower : ∀ input, first input + (gate.delay input output).latest ≤ beginning)
    (upper : ∀ input, ending ≤ last input + (gate.delay input output).earliest) :
    History.StableOn (fun t => y t output) (gate.logic values output) beginning ending := by
  intro t ht₁ ht₂
  apply gate.sampled_at h t output values
  intro input s hs
  apply stable input s
  · have := lower input
    have := hs.1
    linarith
  · have := upper input
    have := hs.2
    linarith

theorem instantaneous_settling (gate : Combinational I O) (x : History I.Bundle) :
    gate.settling x (History.map gate.logic x) := by
  intro t output values stable
  have current : x t = values := by
    funext input
    have nonnegative := le_trans (gate.delay input output).nonnegative
      (gate.delay input output).ordered
    exact stable input t (by linarith) (le_refl _)
  exact congrArg (fun values => gate.logic values output) current

theorem settling_receptive (gate : Combinational I O) : Behavior.Receptive gate.settling :=
  fun x => ⟨History.map gate.logic x, gate.instantaneous_settling x⟩

/-- Different input arrival times and pair-specific delays are retained. -/
theorem settles_after (gate : Combinational I O) {x : History I.Bundle} {y : History O.Bundle}
    (h : gate.settling x y) (arrival : I.Port → Time) (values : I.Bundle)
    (stable : ∀ input, History.StableFrom (fun t => x t input) (values input) (arrival input))
    (output : O.Port) (deadline : Time)
    (budget : ∀ input, arrival input + (gate.delay input output).latest ≤ deadline) :
    History.StableFrom (fun t => y t output) (gate.logic values output) deadline := by
  intro t ht
  apply h t output values
  intro input s hs _
  apply stable input s
  have := budget input
  linarith

end Combinational

inductive Cell : Interface → Interface → Type 1 where
  | sampled (gate : Combinational I O) : Cell I O
  | settling (gate : Combinational I O) : Cell I O

def Cell.denote : {I O : Interface} → Cell I O → Behavior I.Bundle O.Bundle
  | _, _, .sampled gate => gate.sampled
  | _, _, .settling gate => gate.settling

theorem Cell.receptive {I O : Interface} (cell : Cell I O) : Behavior.Receptive cell.denote := by
  cases cell with
  | sampled gate => exact gate.sampled_receptive
  | settling gate => exact gate.settling_receptive

end LeanVHDL.Timing
