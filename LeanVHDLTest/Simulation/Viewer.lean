/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Clock
import LeanVHDLTest.Examples.LeanFiles.GenericOperator.Transition
import LeanVHDLTest.Examples.LeanFiles.Hierarchy
import LeanVHDLTest.Frontend.Include

/-!
# Waveform data and editor navigation tests

The tests use the same timed design and hierarchy as the Infoview examples.
They check that the viewer can recover hidden updates, select the correct
instance and reveal the exact identifier in a shared signal declaration.
The checks run in the native test library without an editor or browser.
-/

namespace LeanVHDLTest.ViewerTests

open LeanVHDL LeanVHDL.Widgets

/-- Fail the suite on an inconsistent observation. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Metadata must remain available when the design is imported by another module. -/
private def clockRef : Option SourceReference := vhdlLocation% Examples.Clock.source

/-- The extra directory component is relative to the declaring module. -/
private def includedRef : Option SourceReference := vhdlLocation% Include.dut

/-- A collapsed edge retains both updates and the terminal still shows settled values. -/
private def timed : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.Clock.source (limits := .untilTime (.of 1 .us)))
  let compact ← IO.ofExcept (Waveform.ofTrace trace)
  let view ← IO.ofExcept (Waveform.ofTrace trace (interactive := true))
  ensure (compact.ticks.size == 201 && view.ticks.size == 402 && trace.events.size == 400)
    "expected 200 clock edges and 200 zero-delay updates"
  ensure (view.toText == compact.toText && !view.expanded) "settled terminal output changed"
  let [clk, mirror] := view.rows.toList | throw (IO.userError "missing clock waveforms")
  let some rise := clk.samples[1]? | throw (IO.userError "missing first rising edge")
  let some copy := mirror.samples[1]? | throw (IO.userError "missing copied edge")
  let some next := clk.samples[3]? | throw (IO.userError "missing second rising edge")
  let a := view.ticks[rise.tick]!
  let b := view.ticks[next.tick]!
  let c := view.ticks[copy.tick]!
  ensure (a.delta == 0 && c.delta == 1 && a.timeFs == c.timeFs) "lost propagation delta"
  ensure (a.timeFs == "5000000" && b.timeFs == "15000000") "wrong 10 ns cursor interval"
  let .ok payload := Lean.fromJson? (α := Waveform) (Lean.toJson view)
    | throw (IO.userError "widget payload did not round-trip")
  ensure (payload.toText == compact.toText) "widget payload changed the trace"

/-- Retain a numeric update at quiescence without adding time to the trace. -/
private def finalValue : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.GenericOperator.transition
    (genericMap := some "integer, 3, 5"))
  let view ← IO.ofExcept (Waveform.ofTrace trace (interactive := true))
  let [row] := view.rows.toList | throw (IO.userError "expected one transition signal")
  let [a, b] := row.samples.toList | throw (IO.userError "missing terminal sample")
  ensure (!row.binary && a.tick == 0 && a.value == "3" && b.value == "5")
    "incorrect integer transition"
  ensure (b.tick + 1 == view.ticks.size && view.ticks[b.tick]?.any (·.timeFs == "2000000"))
    "the final sample must coincide with the last tick at 2 ns"

/-- Repeated port names share a declaration but remain distinct trace channels. -/
private def instances : IO Unit := do
  let source := Examples.Hierarchy.source
  let result ← IO.ofExcept (LeanVHDL.trace source (top := "bench"))
  let doc := SourceDocument.ofTree source "file:///test.lean" ⟨7, 9⟩
  let view ← IO.ofExcept (Waveform.ofTrace result (doc := some doc))
  let xs := view.rows.filter (·.name == "x")
  let [a, b] := xs.toList | throw (IO.userError "expected two ports called x")
  ensure (a.hierarchy == #["bench", "direct_map"] &&
    b.hierarchy == #["bench", "expression_map"]) "port hierarchy collapsed"
  ensure (a.location.isSome && a.location == b.location) "port declaration lookup failed"
  let .error _ := Waveform.ofTrace result (some "x")
    | throw (IO.userError "ambiguous local name selected an arbitrary port")

/-- Distinguish adjacent identifiers and translate byte offsets after Unicode text. -/
private def navigation : IO Unit := do
  let some (mod, .embedded line column) := clockRef
    | throw (IO.userError "missing embedded location")
  ensure (mod == `LeanVHDLTest.Examples.LeanFiles.Clock) "lost declaring module"
  let some (_, .included path) := includedRef | throw (IO.userError "missing included location")
  ensure (path == "../Examples/VHDLfiles/half_adder.vhdl") "lost module-relative path"
  let source := Examples.Clock.source
  let trace ← IO.ofExcept (LeanVHDL.trace source (limits := .untilTime 0))
  let doc := SourceDocument.ofTree source "file:///Clock.lean" ⟨line, column⟩
  let some clk := trace.signal? "clk" | throw (IO.userError "missing clock signal")
  let some mirror := trace.signal? "mirror" | throw (IO.userError "missing clock copy")
  let some x := doc.location? clk | throw (IO.userError "missing clock location")
  let some y := doc.location? mirror | throw (IO.userError "missing copy location")
  ensure (x.range.start.line == line + 5 && x.range.start.character == 11 &&
    x.range.end.character == 14 && y.range.start.character == 16 &&
    y.range.end.character == 22) "expected the individual identifiers in the declaration"
  let text := "α🕒 clk"
  let unicode := {doc with text := Lean.FileMap.ofString text, start := ⟨3, 5⟩, names := {}}
  let some loc := unicode.location? {clk with origin := ⟨0, some ⟨7, 10⟩⟩}
    | throw (IO.userError "missing Unicode location")
  ensure (loc.range.start == ⟨3, 9⟩ && loc.range.end == ⟨3, 12⟩) "wrong UTF-16 column"

/-- Run the widget data regressions without launching a browser. -/
def run : IO Unit := do
  timed
  finalValue
  instances
  navigation
  IO.println "Viewer tests passed for timed cursors, hidden deltas, hierarchy and source ranges."

end LeanVHDLTest.ViewerTests
