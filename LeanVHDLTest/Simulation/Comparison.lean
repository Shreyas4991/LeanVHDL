/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Histories
import LeanVHDLTest.Examples.LeanFiles.Scheduling.Glitch
import LeanVHDLTest.Examples.LeanFiles.Scheduling.Postponed

/-!
# Regression tests for timed comparison rules

The native suite checks individual delta events and their settled projection,
exercises the VCD reader with synthetic samples, and verifies that the two
documented comparison rules cannot hide adjacent failures.
-/

namespace LeanVHDLTest.ComparisonTests

open LeanVHDL LeanVHDL.ResolvedCore Differential

/-- Require both transitions of a zero-width pulse before projecting it away. -/
private def glitch : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.Scheduling.Glitch.source)
  let expected : List (Simulation.Instant × Semantic.Value) :=
    [(⟨0, 0⟩, .enumeration 0), (⟨17, 1⟩, .enumeration 1), (⟨17, 2⟩, .enumeration 0)]
  unless trace.history "pulse" == some expected do
    throw (IO.userError "the 17 fs pulse must span deltas one and two")
  let settled ← IO.ofExcept (Timed.histories trace)
  unless settled["bench.pulse"]? == some [(0, "0")] &&
      settled["bench.marker"]? == some [(0, "0"), (17, "1"), (18, "0")] do
    throw (IO.userError "settlement must retain both marker edges and hide the delta pulse")

/-- A scalar and a vector share a local name in separate scopes. The two
changes at time zero check settlement before redundant samples are removed. -/
private def dump : String := r#"$timescale
  10 ps
$end
$scope module bench $end
$var reg 1 ! q $end
$scope module child $end
$var reg 2 # q[1:0] $end
$upscope $end
$upscope $end
$enddefinitions $end
#0
0!
bUZ #
1!
#1
1!
bX1 #
#2
0!
"#

/-- Check physical scale, paths, values and rejection of incomplete or corrupt records. -/
private def decoding : IO Unit := do
  let parsed ← IO.ofExcept (Vcd.parse dump)
  unless parsed["bench.q"]? == some [(0, "1"), (20000, "0")] &&
      parsed["bench.child.q"]? == some [(0, "UZ"), (10000, "X1")] do
    throw (IO.userError "incorrect VCD timescale, scope or settled values")
  for invalid in [dump.replace "10 ps" "0 ps", dump.replace "bUZ #" "",
      dump.replace "bX1 #" "b1 #", dump.replace "#2" "#0", dump ++ "1?\n",
      dump.replace "$scope module child $end" "$scope module child $end\n$upscope $end",
      dump.replace "$enddefinitions" "$incomplete"] do
    if let .ok _ := Vcd.parse invalid then throw (IO.userError s!"accepted invalid VCD\n{invalid}")

/-- A different starting polarity is legal only for the transaction indicator.
Moving a transition or dropping a signal must fail. -/
private def polarity : IO Unit := do
  let original : Vcd.Dump := ({} : Vcd.Dump).insert "bench.toggle" [(0, "0"), (17, "1")]
  let inverse := original.insert "bench.toggle" [(0, "1"), (17, "0")]
  let compare := Timed.compareHistories "attributes" "GHDL 6.0.0 (test)" original
  let .ok .inverted := compare inverse | throw (IO.userError "transaction polarity rejected")
  for bad in [inverse.insert "bench.toggle" [(0, "1"), (18, "0")],
      inverse.insert "bench.toggle" [(0, "1")], inverse.insert "other" [(0, "0")], {}] do
    if let .ok _ := compare bad then throw (IO.userError "missed a transaction history mismatch")
  if let .ok _ := Timed.compareHistories "control" "" original inverse then
    throw (IO.userError "accepted opposite polarity on an ordinary signal")

/-- The exception requires both missed writes. A fixed compiler matches
normally, while a partial fix or the same failure on another release needs review. -/
private def postponed : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.Scheduling.Postponed.edge)
  let lean ← IO.ofExcept (Timed.histories trace)
  let partialWrite := lean.insert "bench.captured" [(0, "0")]
  let missed := partialWrite.insert "bench.edge_now" [(0, "1")]
  let compare := Timed.compareHistories "postponed edge" "GHDL 6.0.0 (test)" lean
  let .ok .matched := compare lean | throw (IO.userError "misclassified matching traces")
  let .ok .missed := compare missed | throw (IO.userError "missed known postponed discrepancy")
  for bad in [partialWrite, missed.insert "bench.stage" [(0, "0")]] do
    if let .ok _ := compare bad then throw (IO.userError "accepted unrelated postponed mismatch")
  if let .ok _ := Timed.compareHistories "postponed edge" "GHDL 6.0.1 (test)" lean missed then
    throw (IO.userError "accepted an unreviewed simulator discrepancy")

/-- Check the conversion and comparison logic without running an external tool. -/
def run : IO Unit := do
  glitch
  decoding
  polarity
  postponed
  IO.println "Timed comparison tests passed for delta settlement, VCD and discrepancy rules."

end LeanVHDLTest.ComparisonTests
