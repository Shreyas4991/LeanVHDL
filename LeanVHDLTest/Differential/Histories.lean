/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Basic
import LeanVHDLTest.Differential.Vcd

/-!
# Comparing physical signal histories

These pure operations convert native values to VCD words and check
settled waveforms against a parsed dump. Native regressions exercise the
comparison rules with small synthetic inputs, without running GHDL.
-/

namespace LeanVHDLTest.Differential.Timed

open LeanVHDL LeanVHDL.ResolvedCore

/-- Encode a scalar from its declared literals, preserving all nine logic states. -/
private def scalar (signal : Simulation.Signal) : Semantic.Value → Except String String
  | .enumeration i => do
    let some literal := signal.literals[i]? | throw s!"unknown literal on {signal.path}"
    match literal.toLower with
    | "false" => return "0"
    | "true" => return "1"
    | _ => return literal
  | .number n => do
    unless n ≥ 0 && n.den == 1 do throw s!"expected nonnegative integer on {signal.path}"
    return String.ofList (Nat.toDigits 2 n.num.toNat)
  | _ => throw s!"unsupported scalar on {signal.path}"

/-- Normalize native changes independently of Infoview formatting and zoom. -/
def histories (trace : Simulation.Trace) : Except String Vcd.Dump := do
  let mut result : Vcd.Dump := {}
  for signal in trace.signals do
    let some samples := trace.history signal.path | throw s!"ambiguous path {signal.path}"
    let changes ← samples.mapM fun (instant, value) => do
      let word ← match value with
        | .array elements => String.join <$> elements.mapM (scalar signal)
        | other => scalar signal other
      return (instant.timeFs, word)
    result := result.insert signal.path (Vcd.settle changes)
  return result

/-- Only the starting polarity is unspecified. Every later transition must
still be a binary toggle at precisely the expected time. -/
private def sameToggles (a b : Vcd.History) : Bool :=
  a.length == b.length && (a.zip b).all fun ((t, x), (u, y)) =>
    t == u && ((x == "0" && y == "1") || (x == "1" && y == "0"))

/-- Recognize the complete GHDL 6.0.0 signature for the wait that resumed
before settlement. A partial write or a different transition is a failure. -/
private def missedWait (lean reference : Vcd.Dump) : Bool :=
  let rise := (Duration.of 2 .ns).timeFs
  let t := (Duration.of 3 .ns).timeFs
  lean["bench.clk"]? == some [(0, "0"), (rise, "1")] &&
  lean["bench.stage"]? == some [(0, "0"), (rise, "1")] &&
  lean["bench.captured"]? == some [(0, "0"), (t, "1")] &&
  lean["bench.edge_now"]? == some [(0, "1"), (t, "0")] &&
  reference["bench.captured"]? == some [(0, "0")] &&
  reference["bench.edge_now"]? == some [(0, "1")]

/-- Distinguish exact matches, unspecified polarity and the recorded tool discrepancy. -/
inductive Outcome where
  /-- All initial values and physical transitions agree. -/
  | matched
  /-- The transaction indicator has the opposite, equally valid starting value. -/
  | inverted
  /-- GHDL 6.0.0 missed both writes in the postponed edge fixture. -/
  | missed
  deriving BEq, Repr

/-- Compare both path sets and complete settled histories. The two special
rules apply only to their named fixtures and specific signals. -/
def compareHistories (label version : String) (lean reference : Vcd.Dump) :
    Except String Outcome := do
  let mut outcome := Outcome.matched
  let gap := label == "postponed edge" && version.startsWith "GHDL 6.0.0 " &&
    missedWait lean reference
  for (path, _) in reference do
    unless lean.contains path do throw s!"missing Lean signal {path}"
  for (path, expected) in lean do
    let some actual := reference[path]? | throw s!"missing GHDL signal {path}"
    if expected == actual then continue
    if label == "attributes" && path == "bench.toggle" && sameToggles expected actual then
      outcome := .inverted
      continue
    if gap && (path == "bench.captured" || path == "bench.edge_now") then continue
    throw s!"{path} (fs, value)\nLean {repr expected}\nGHDL {repr actual}"
  return if gap then .missed else outcome

end LeanVHDLTest.Differential.Timed
