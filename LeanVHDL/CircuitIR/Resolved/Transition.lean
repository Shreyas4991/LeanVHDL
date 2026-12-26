/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Denotation

/-!
# Clock transitions of a resolved circuit

A transition relates two snapshots through the signal equations before
and after a simultaneous register update. The relation mentions no
schedule. Its unique successor is the snapshot produced by Machine.step.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore

/-- A register holds its own contribution between active edges. -/
theorem Register.hold (r : Register n) (old current : Values n Logic)
    (v : Logic) (x : Term n) (h : r.active old current = false) :
    r.sample old current v x = v := by
  simp [sample, h]

/-- On an active edge the data input is sampled before any other update. -/
theorem Register.capture (r : Register n) (old current : Values n Logic)
    (v : Logic) (x : Term n) (h : r.active old current = true) :
    r.sample old current v x = x.eval ieee current := by
  simp [sample, h]

namespace Machine

variable (m : Machine) (prior : Sample m.signals.size) (env : Environment m.signals.size Logic)

/-- A legal successor has the simultaneous next storage and the corresponding
settled observation. Both solutions use the same external input vector. -/
def Transition (next : Sample m.signals.size) : Prop :=
  ∃ before after,
    Satisfies m.graph ieee env prior.storage.read before ∧
    next.storage = m.clock prior before ∧
    next.previous = some after ∧
    Satisfies m.graph ieee env next.storage.read after.get

/-- The checked evaluator computes precisely the transition relation. -/
theorem transition_iff (next : Sample m.signals.size) :
    m.Transition prior env next ↔ m.step prior env = next := by
  constructor
  · rintro ⟨before,after,pre,storage,obs,post⟩
    have e := (m.schedule.satisfies_iff ieee env prior.storage.read before).mp pre
    have f := (m.schedule.satisfies_iff ieee env next.storage.read after.get).mp post
    have levels : m.schedule.snapshot ieee env next.storage.read = after :=
      Vector.ext fun i hi => congrFun f ⟨i,hi⟩
    rw [← e] at storage
    change next.storage = m.clock prior (m.schedule.snapshot ieee env prior.storage.read).get at storage
    unfold step
    simp only [← storage, levels]
    rw [← obs]
  · rintro rfl
    refine ⟨_,_,?_,rfl,rfl,?_⟩
    · exact (m.schedule.satisfies_iff ieee env prior.storage.read _).mpr rfl
    · exact (m.schedule.satisfies_iff ieee env _ _).mpr rfl

/-- Every prior snapshot and fixed stimulus admit a unique next snapshot. -/
theorem unique_transition :
    ∃ next, m.Transition prior env next ∧ ∀ y, m.Transition prior env y → y = next := by
  refine ⟨_, (m.transition_iff prior env _).mpr rfl, ?_⟩
  exact fun y hy => ((m.transition_iff prior env y).mp hy).symm

/-- No previous clock observation means no register update. -/
theorem first_sample (h : prior.previous = none) :
    (m.step prior env).storage = prior.storage := by
  simp [step, clock, h]

end Machine
end LeanVHDL.CircuitIR.Resolved
