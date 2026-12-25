/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Machine

/-!
# From signal equations to observable ports

The observation relation hides internal nets by existential quantification.
Its executable characterization follows from the schedule theorem and is
valid for any interpretation of the signal operators. A downstream timing
model can supply its own carrier, inputs and register histories.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore

namespace Machine

/-- External outputs in declaration order. A pad exposes its effective
value, including the drive supplied by the environment. -/
def project (m : Machine) (x : Values m.signals.size V) : (m.interface false V).Bundle :=
  fun i => x (m.effective ((m.ports false).get i))

/-- The observable behavior with external sources and storage fixed.
No evaluation order occurs in this specification. -/
def Denotes (m : Machine) (alg : Algebra V) (env : Environment m.signals.size V)
    (s : State m.signals.size V) (output : (m.interface false V).Bundle) : Prop :=
  ∃ x, Satisfies m.graph alg env s x ∧ m.project x = output

/-- Execution computes exactly the output admitted by the equations. -/
theorem denotes_iff (m : Machine) (alg : Algebra V) (env : Environment m.signals.size V)
    (s : State m.signals.size V) (output : (m.interface false V).Bundle) :
    m.Denotes alg env s output ↔ m.project (m.schedule.settle alg env s) = output := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact congrArg m.project ((m.schedule.satisfies_iff alg env s x).mp h)
  · intro h
    exact ⟨_,(m.schedule.satisfies_iff alg env s _).mpr rfl,h⟩

/-- Every checked circuit has one observation for fixed inputs and state. -/
theorem unique_output (m : Machine) (alg : Algebra V) (env : Environment m.signals.size V)
    (s : State m.signals.size V) :
    ∃ output, m.Denotes alg env s output ∧ ∀ y, m.Denotes alg env s y → y = output := by
  refine ⟨_, (m.denotes_iff alg env s _).mpr rfl, ?_⟩
  exact fun y hy => ((m.denotes_iff alg env s y).mp hy).symm

end Machine

end LeanVHDL.CircuitIR.Resolved
