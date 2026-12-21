/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Vcd
import LeanVHDLTest.Examples.LeanFiles.DeltaChain
import LeanVHDLTest.Examples.LeanFiles.Scheduling.Glitch
import LeanVHDLTest.Examples.LeanFiles.SharedBus.Export
import LeanVHDLTest.Examples.LeanFiles.Verification.Finish
import LeanVHDLTest.Examples.LeanFiles.Verification.Stop

/-!
# Regression tests for simulation exports

These tests decode native VCD files and compare the resulting physical-time
histories with the expected circuit behavior. Separate JSON checks inspect
individual delta cycles, exact timestamps and the statement that ended a run.
All fixtures run inside Lean.
-/

namespace LeanVHDLTest.ExportTests

open LeanVHDL LeanVHDL.Simulation LeanVHDL.Widgets Examples

/-- Fail the suite with the property violated by the exporter. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Read a nested field from a parsed JSON document. Missing keys are errors. -/
private def field (doc : Lean.Json) (keys : List String) : IO Lean.Json :=
  IO.ofExcept (keys.foldlM (fun j key => j.getObjVal? key) doc)

/-- Check the raw records as well as decoded histories. The independent
reader also settles changes, so histories alone could hide extra edges. -/
private def settlement : IO Unit := do
  let chain ← IO.ofExcept (LeanVHDL.trace DeltaChain.source)
  let initial ← IO.ofExcept chain.toVcd
  let dump ← IO.ofExcept (Differential.Vcd.parse initial)
  ensure (dump.size == 3 && dump.toList.all (·.2 == [(0, "1")]) &&
    ((initial.splitOn "#0\n").getLast!.splitOn "\n").length == 4)
    "expected exactly three settled values at time zero"
  let trace ← IO.ofExcept (LeanVHDL.trace Scheduling.Glitch.source)
  let text ← IO.ofExcept trace.toVcd
  let changes ← IO.ofExcept (Differential.Vcd.parse text)
  ensure (changes["bench.marker"]? == some [(0, "0"), (17, "1"), (18, "0")] &&
    changes["bench.pulse"]? == some [(0, "0")]) "lost a marker edge or retained a glitch"
  let some pulse := trace.signal? "pulse" | throw (IO.userError "missing pulse")
  ensure ((text.splitOn s!"s{pulse.object.index}\n").length == 2)
    "redundant VCD change for a pulse confined to one physical instant"
  let doc ← IO.ofExcept (Lean.Json.parse trace.toJson.compress)
  let events ← IO.ofExcept (← field doc ["events"]).getArr?
  ensure (events.size == 4 && (← field events[1]! ["instant", "timeFs"]) == .str "17" &&
    (← field events[1]! ["instant", "delta"]) == Lean.toJson 1 &&
    (← field events[2]! ["instant", "delta"]) == Lean.toJson 2 &&
    (← field events[1]! ["value"]) == Lean.toJson 1 &&
    (← field events[2]! ["value"]) == Lean.toJson 0) "JSON lost the 17 fs pulse"

/-- Repeated port names must retain both instance paths. Open the two files
produced by the widget save handler for a filtered bus display. -/
private def sharedBus : IO Unit := IO.FS.withTempDir fun dir => do
  let trace ← IO.ofExcept (LeanVHDL.trace SharedBus.bench (imports := [SharedBus.transceiver])
    (limits := .untilTime (.of 40 .ns)))
  let source ← Lean.Server.WithRpcRef.mk trace
  let request : ExportRequest := {source, stem := "bus", format := "vcd"}
  let _ ← request.save dir
  let _ ← {request with format := "json"}.save dir
  for bad in [request, {request with stem := "../bus"}, {request with format := "lean"}] do
    let .error _ ← (bad.save dir).toBaseIO | throw (IO.userError "unsafe export accepted")
  let text ← IO.FS.readFile (dir / "bus.vcd")
  let dump ← IO.ofExcept (Differential.Vcd.parse text)
  let expected := [(0, "ZZZZ"), (5000000, "1010"), (15000000, "1XX0"),
    (25000000, "1100"), (35000000, "ZZZZ")]
  ensure (dump.size == 16 && text.contains "pins[3:0]" &&
    dump["bench.device_a.pins"]? == some expected &&
    dump["bench.device_b.pins"]? == some expected &&
    dump["bench.read_a"]?.bind List.head? == some (0, "XXXX"))
    "VCD lost port hierarchy, resolution, strength conversion or physical time"
  let doc ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (dir / "bus.json")))
  ensure (doc == Lean.toJson trace) "file and in-memory exports differ"
  trace.writeVcd (dir / "api.vcd")
  trace.writeJson (dir / "api.json")
  ensure ((← IO.FS.readFile (dir / "api.vcd")) == text &&
    (← IO.FS.readFile (dir / "api.json")) == (← IO.FS.readFile (dir / "bus.json")))
    "widget and direct API produced different files"
  let view ← IO.ofExcept (Waveform.ofTrace trace (some "bench.lines") (interactive := true))
  let decoded ← IO.ofExcept (Lean.fromJson? (α := Waveform) (Lean.toJson view))
  let [row] := decoded.rows.toList | throw (IO.userError "missing bus row")
  ensure (row.vectorRange == some ⟨3, 0, false⟩ && row.samples.any (·.value == "1XX0"))
    "viewer lost the bus range or contested bits"

set_option linter.style.emptyLine false in
/-- Use asymmetric words to expose reversal. A one-element vector is still
indexed and a negative integer needs the full signed representation. -/
private def representations : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    library ieee;
    use ieee.std_logic_1164.all;

    entity bench is
    end entity;

    architecture sim of bench is
      signal weak : std_logic_vector(4 to 9) := "LHZW-U";
      signal single : bit_vector(7 downto 7) := "1";
      signal count : integer := -2;
      signal ready : boolean := true;
      type phase is (empty, writing, done);
      signal state : phase := done;
      signal timeout : time := 1 fs;
    begin
      weak <= "01ZXXX" after 1 fs;
    end architecture;
  |]))
  let text ← IO.ofExcept trace.toVcd
  let dump ← IO.ofExcept (Differential.Vcd.parse text)
  ensure (text.contains "weak[4:9]" && text.contains "single[7:7]" &&
    dump["bench.weak"]? == some [(0, "01ZXXX")] &&
    dump["bench.single"]? == some [(0, "1")] && dump["bench.ready"]? == some [(0, "1")] &&
    dump["bench.state"]? == some [(0, "10")] &&
    dump["bench.timeout"]? == some [(0, String.ofList (List.replicate 63 '0') ++ "1")] &&
    dump["bench.count"]? == some [(0, "11111111111111111111111111111110")])
    "incorrect range, logic conversion, boolean or signed encoding"
  let view ← IO.ofExcept (Waveform.ofTrace trace (some "weak") (interactive := true))
  let [row] := view.rows.toList | throw (IO.userError "missing ascending vector")
  ensure (row.vectorRange == some ⟨4, 9, true⟩ &&
    row.samples.map (·.value) == #["LHZW-U", "01ZXXX"]) "native display lost logic strength"
  let signals ← IO.ofExcept (← field trace.toJson ["signals"]).getArr?
  let literals ← IO.ofExcept (← field signals[0]! ["literals"]).getArr?
  let indices ← IO.ofExcept (← field signals[0]! ["initial"]).getArr?
  let original ← indices.mapM fun i => do
    let pos ← IO.ofExcept i.getNat?
    IO.ofExcept literals[pos]!.getStr?
  ensure (String.join original.toList == "LHZW-U") "JSON lost the initial nine-state value"

/-- A quiet termination extends the VCD window. JSON also identifies the
caller and preserves explicit zero separately from an omitted status. -/
private def completion : IO Unit := do
  let stopped ← IO.ofExcept (LeanVHDL.trace Verification.Stop.source)
  ensure ((← IO.ofExcept stopped.toVcd).endsWith "#3000000\n") "lost quiet STOP time"
  let finished ← IO.ofExcept (LeanVHDL.trace Verification.Finish.source)
  let result ← field finished.toJson ["completion"]
  let site ← field result ["request"]
  let messages ← IO.ofExcept (← field finished.toJson ["messages"]).getArr?
  ensure ((← field result ["kind"]) == .str "finished" &&
    (← field site ["status"]) == Lean.toJson 0 && (← field site ["path"]) == .str "bench.checker" &&
    (← field site ["instant", "delta"]) == Lean.toJson 1 &&
    (← field site ["origin", "span"]) != .null &&
    (← field messages[0]! ["text"]) == .str "Checked 3 rising edges") "lost FINISH or report"
  let .finished request := finished.completion | throw (IO.userError "expected FINISH")
  let omitted := {finished with completion := .finished {request with status := none}}
  ensure ((← field omitted.toJson ["completion", "request", "status"]) == .null)
    "omitted status became zero"
  let late := {stopped with instants := #[{}, ⟨9007199254740993, 0⟩], completion := .timeLimit}
  let instants ← IO.ofExcept (← field late.toJson ["instants"]).getArr?
  ensure ((← field instants[1]! ["timeFs"]) == .str "9007199254740993" &&
    (← IO.ofExcept late.toVcd).endsWith "#9007199254740993\n") "rounded a large time"

/-- Broken object references, inconsistent widths and non-monotone instants
must fail before the writer opens a destination. -/
private def invalid : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace SharedBus.bench (imports := [SharedBus.transceiver])
    (limits := .untilTime (.of 5 .ns)))
  let some bus := trace.signal? "lines" | throw (IO.userError "missing lines")
  let extended := {bus with hierarchy := #["bench", "a.b"], name := "signals $end"}
  let safe : Trace := {signals := #[extended]}
  let encoded ← IO.ofExcept safe.toVcd
  let dump ← IO.ofExcept (Differential.Vcd.parse encoded)
  ensure (dump.size == 1 && (encoded.splitOn "$scope module ").length == 3 &&
    !encoded.contains "signals $end") "extended identifier changed the VCD structure"
  let broken : Trace := {signals := #[{bus with initial := .array []}]}
  let empty : Trace := {signals := #[{bus with vectorRange := some ⟨0, 1, false⟩}]}
  let missing := {trace with signals := #[]}
  let unordered := {trace with instants := #[{}, ⟨2, 0⟩, ⟨1, 0⟩]}
  let unknown := {trace with signals := #[bus]}
  for bad in [broken, empty, missing, unordered, unknown] do
    if let .ok _ := bad.toVcd then throw (IO.userError "accepted invalid VCD trace")
  IO.FS.withTempDir fun dir => do
    let path := dir / "keep.vcd"
    IO.FS.writeFile path "keep"
    try broken.writeVcd path catch _ => pure ()
    ensure ((← IO.FS.readFile path) == "keep") "rejected VCD overwrote a file"

/-- Run the export and vector presentation checks without an external simulator. -/
def run : IO Unit := do
  settlement
  sharedBus
  representations
  completion
  invalid
  IO.println "Export tests passed for settled VCD, delta JSON and Infoview saves."

end LeanVHDLTest.ExportTests
