/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

/-!
# Transfer times for two queues and a one-byte bridge

The model schedules each byte directly from clock edges and capacity.
It uses absolute transfer times, so it has no Gray pointers, synchronizer
registers or wrapped indices. All times are in nanoseconds.
-/

namespace LeanVHDLTest.FIFOChain

/-- Rising edges start at half a period. A stopped clock resumes at its original phase. -/
structure Clock where
  /-- Half-period in nanoseconds, strictly positive in every schedule. -/
  half : Nat
  /-- Omit rising edges at or after this time until the clock resumes. -/
  stop : Nat := 0
  /-- First time at which rising edges are allowed again. -/
  resume : Nat := 0

/-- First nominal edge strictly after a time, before suppressing clock pulses. -/
private def nominal (c : Clock) (t : Nat) : Nat :=
  c.half + 2 * c.half * ((t + c.half) / (2 * c.half))

/-- Coincident edges see old values. Skip an entire pause in one step. -/
private def afterEdge (c : Clock) (t : Nat) : Nat :=
  let edge := nominal c t
  if c.stop ≤ edge && edge < c.resume then nominal c (c.resume - 1) else edge

/-- A remote change can enable a transfer after two sampling edges. -/
private def usable (c : Clock) (change : Nat) : Nat :=
  afterEdge c (afterEdge c (afterEdge c change))

/-- Four boundaries crossed by a byte in order. -/
structure Schedule where
  /-- Producer writes the first FIFO. -/
  writes : Array Nat := #[]
  /-- The bridge fetches the byte into its holding register. -/
  fetches : Array Nat := #[]
  /-- The bridge writes the second FIFO. -/
  sends : Array Nat := #[]
  /-- Consumer reads the second FIFO. -/
  reads : Array Nat := #[]

/-- Reusing a slot requires the corresponding read to cross back first. -/
private def slot (clk : Clock) (reads : Array Nat) (i : Nat) : Nat :=
  if i < 4 then 0 else usable clk reads[i - 4]!

/-- A byte may replace its predecessor on the same link edge that sends it.
The new byte must wait until at least the following edge to leave. -/
def predict (source link sink : Clock) (count : Nat) : Schedule := Id.run do
  let mut s : Schedule := {}
  for i in [:count] do
    let write := max (afterEdge source (s.writes.back?.getD 0)) (slot source s.fetches i)
    let fetch := max (usable link write) (s.sends.back?.getD 0)
    let send := max (afterEdge link fetch) (slot link s.reads i)
    let read := max (usable sink send) (afterEdge sink (s.reads.back?.getD 0))
    s := ⟨s.writes.push write, s.fetches.push fetch, s.sends.push send, s.reads.push read⟩
  return s

end LeanVHDLTest.FIFOChain
