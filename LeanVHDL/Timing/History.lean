/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Signal histories over real time

A `History` gives a signal's value at each real-valued time. Negative times describe the
signal before time zero. The model chooses a common unit for all times and delays.

The history operations combine signals and express stability on intervals, agreement up to a
deadline and bounds on real-valued signals.
-/

@[expose] public section

namespace LeanVHDL.Timing

abbrev Time := ℝ
abbrev History (A : Type) := Time → A

namespace History

def map (f : A → B) (x : History A) : History B := fun t => f (x t)
def zip (x : History A) (y : History B) : History (A × B) := fun t => (x t, y t)

@[simp] theorem map_id (x : History A) : map id x = x := rfl
@[simp] theorem map_comp (f : A → B) (g : B → C) (x : History A) :
    map g (map f x) = map (g ∘ f) x := rfl
@[simp] theorem fst_zip (x : History A) (y : History B) : map Prod.fst (zip x y) = x := rfl
@[simp] theorem snd_zip (x : History A) (y : History B) : map Prod.snd (zip x y) = y := rfl
@[simp] theorem zip_fst_snd (x : History (A × B)) :
    zip (map Prod.fst x) (map Prod.snd x) = x := rfl

def StableOn (x : History A) (value : A) (first last : Time) : Prop :=
  ∀ t, first ≤ t → t ≤ last → x t = value

def StableFrom (x : History A) (value : A) (first : Time) : Prop :=
  ∀ t, first ≤ t → x t = value

def AgreeThrough (first second : History A) (deadline : Time) : Prop :=
  ∀ t, t ≤ deadline → first t = second t

/-- A continuous-valued settling property, usable for a sensor/plant contract. -/
def SettledWithin (x : History ℝ) (target tolerance : ℝ) (first : Time) : Prop :=
  0 ≤ tolerance ∧ ∀ t, first ≤ t → |x t - target| ≤ tolerance

def Envelope (x lower upper : History ℝ) : Prop :=
  ∀ t, lower t ≤ x t ∧ x t ≤ upper t

end History
end LeanVHDL.Timing
