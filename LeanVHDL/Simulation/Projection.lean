/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Basic

/-!
# Projecting a waveform onto a driver

Each assignment replaces part of the future waveform of one scalar driver.
Transport keeps all earlier transactions. Inertial delay can cancel a pending
pulse while retaining the start of an uninterrupted run of equal values.
The current driver value is stored separately and cannot be cancelled.
-/

namespace LeanVHDL.Simulation

/-- Apply the marking rules of VHDL-2008 §10.5.2.2. Both waveforms are ordered
by absolute femtoseconds. The caller checks that the rejection limit fits the
first delay and passes zero for transport. New transactions are always retained,
including short pulses written together in a single waveform.

The cutoff comparison is strict. An edge already committed in this cycle is
absent from `old`, even when it falls exactly on the cutoff. -/
def Transaction.project (old : List Transaction) (first : Transaction)
    (later : List Transaction) (rejectFs : Nat) : List Transaction := Id.run do
  let earlier := old.takeWhile (·.timeFs < first.timeFs)
  let new := first :: later
  if rejectFs == 0 then return earlier ++ new
  let cutoff := first.timeFs - rejectFs
  let mut result := new
  let mut adjacent := true
  for tx in earlier.reverse do
    adjacent := adjacent && tx.value == first.value
    if tx.timeFs < cutoff || adjacent then result := tx :: result
  return result

end LeanVHDL.Simulation
