/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

module

public import LeanVHDL.Timing.Relation
public import Mathlib.Tactic.Linarith

/-!
# Delay windows and initialized feedback

A `DelayWindow` describes the earliest and latest delay along a signal path. It determines
which past samples may affect the current output and supports adding delays along
consecutive paths.

`guardedDelay` models feedback with a strictly positive delay. It reads the supplied initial
history whenever the delayed sample precedes time zero.
-/

@[expose] public section

namespace LeanVHDL.Timing

structure DelayWindow where
  earliest : Time
  latest : Time
  nonnegative : 0 ≤ earliest
  ordered : earliest ≤ latest

namespace DelayWindow

def exact (delay : Time) (nonnegative : 0 ≤ delay) : DelayWindow :=
  ⟨delay, delay, nonnegative, le_refl _⟩

def add (first second : DelayWindow) : DelayWindow :=
  ⟨first.earliest + second.earliest, first.latest + second.latest,
    add_nonneg first.nonnegative second.nonnegative, add_le_add first.ordered second.ordered⟩

def Samples (window : DelayWindow) (now sample : Time) : Prop :=
  now - window.latest ≤ sample ∧ sample ≤ now - window.earliest

theorem sample_not_future {window : DelayWindow} {now sample : Time}
    (h : window.Samples now sample) : sample ≤ now := by
  have := window.nonnegative
  dsimp [Samples] at h
  linarith

end DelayWindow

structure PositiveDelay where
  value : Time
  positive : 0 < value

/-- A feedback guard is an initialized delay element. Its initial contents are
read for times before zero; this boundary is explicit in the IR. -/
noncomputable def guardedDelay (initial : History A) (delay : PositiveDelay)
    (input : History A) : History A :=
  fun t => if t < delay.value then initial (t - delay.value) else input (t - delay.value)

end LeanVHDL.Timing
