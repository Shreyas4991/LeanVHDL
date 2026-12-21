/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Ghdl
import LeanVHDLTest.Differential.Histories
import LeanVHDLTest.Examples.LeanFiles.Arrays.GrayCode
import LeanVHDLTest.Examples.LeanFiles.Arrays.Scratchpad
import LeanVHDLTest.Examples.LeanFiles.Contention
import LeanVHDLTest.Examples.LeanFiles.Delay.Cancellation
import LeanVHDLTest.Examples.LeanFiles.Delay.Inertial
import LeanVHDLTest.Examples.LeanFiles.Delay.Rejection
import LeanVHDLTest.Examples.LeanFiles.Delay.Transport
import LeanVHDLTest.Examples.LeanFiles.DeltaChain
import LeanVHDLTest.Examples.LeanFiles.LaneSelector.Bench
import LeanVHDLTest.Examples.LeanFiles.Records.PacketBuffer
import LeanVHDLTest.Examples.LeanFiles.Register
import LeanVHDLTest.Examples.LeanFiles.Scheduling.Attributes
import LeanVHDLTest.Examples.LeanFiles.Scheduling.Glitch
import LeanVHDLTest.Examples.LeanFiles.Scheduling.Postponed
import LeanVHDLTest.Examples.LeanFiles.Sequential.ALU.Bench
import LeanVHDLTest.Examples.LeanFiles.Sequential.Controller
import LeanVHDLTest.Examples.LeanFiles.Sequential.Counter
import LeanVHDLTest.Examples.LeanFiles.SharedBus.Bench

/-!
# Comparing timed simulations with GHDL

The suite runs the same embedded testbenches through LeanVHDL and GHDL.
It compares the settled initial value and every subsequent physical change
on every signal, including ports in child instances. Only the transaction
toggle and the minimal postponed-edge reproducer have special rules.
-/

namespace LeanVHDLTest.Differential.Timed

open LeanVHDL LeanVHDLTest.Examples

/-- A closed testbench and any units analyzed before it in WORK. -/
private structure Bench where
  /-- Stable name for filtering and diagnostics. -/
  label : String
  /-- The unit declaring the top entity `bench`. -/
  source : VHDLFrontEnd.CST.Tree
  /-- Dependencies in analysis order. -/
  imports : List VHDLFrontEnd.CST.Tree := []
  /-- Record paths to expose as simple VCD probes in the reference run.
  Each entry corresponds to an architecture in source order. -/
  probes : List (String × List String) := []
  /-- Inclusive observation window for free-running clocks. -/
  stopNs : Option Nat := none

/-- Exercise the examples through the same quotations used by the native tests. -/
private def cases : List Bench := [
  {label := "delta chain", source := DeltaChain.source},
  {label := "delta glitch", source := Scheduling.Glitch.source},
  {label := "transport", source := Delay.Transport.source},
  {label := "inertial", source := Delay.Inertial.source},
  {label := "rejection", source := Delay.Rejection.source},
  {label := "cancellation", source := Delay.Cancellation.source},
  {label := "contention", source := Contention.source},
  {label := "register", source := Register.source, stopNs := some 20},
  {label := "shared bus", source := SharedBus.bench, imports := [SharedBus.transceiver],
    stopNs := some 40},
  {label := "attributes", source := Scheduling.Attributes.source},
  {label := "postponed", source := Scheduling.Postponed.source},
  {label := "postponed edge", source := Scheduling.Postponed.edge},
  {label := "packet buffer", source := Records.PacketBuffer.source},
  {label := "lane selector", source := LaneSelector.bench, imports := [LaneSelector.selector],
    probes := [("bench.mux", ["inputs(0)", "inputs(1)", "selected"]),
               ("bench", ["inputs(3)", "inputs(2)", "result"])]},
  {label := "gray code", source := Arrays.GrayCode.source},
  {label := "scratchpad", source := Arrays.Scratchpad.source},
  {label := "counter", source := Sequential.Counter.source, stopNs := some 50},
  {label := "controller", source := Sequential.Controller.source, stopNs := some 40},
  {label := "alu", source := Sequential.ALU.bench, imports := [Sequential.ALU.operations]}
]

/-- GHDL's VCD writer omits record signals. In the reference copy
only, mirror each packet field onto an ordinary bit or vector. These
concurrent assignments add a delta, so compare settled physical times.
Require a unique architecture body in every instrumented source. -/
private def referenceSource (bench : Bench) :
    Except String (String × List (String × String)) := do
  let units := (bench.imports ++ [bench.source]).map (·.source)
  if bench.probes.isEmpty then return (String.intercalate "\n" units, [])
  unless units.length == bench.probes.length do throw "expected probes for each design unit"
  let mut sources := #[]
  let mut names := []
  for text in units, (instancePath, packets) in bench.probes do
    let [header, body] := text.splitOn "begin" | throw "ambiguous probe insertion site"
    let mut declarations := header
    let mut assignments := "begin\n"
    for packet in packets, i in [:packets.length] do
      for (field, type) in [("valid", "bit"), ("data", "bit_vector(3 downto 0)")] do
        let probe := s!"probe_{i}_{field}"
        let actual := packet ++ "." ++ field
        declarations := declarations ++ s!"signal {probe} : {type};\n"
        assignments := assignments ++ s!"{probe} <= {actual};\n"
        names := (instancePath ++ "." ++ probe, instancePath ++ "." ++ actual) :: names
    sources := sources.push (declarations ++ assignments ++ body)
  return (String.intercalate "\n" sources.toList, names)

/-- Analyze the quoted sources in a fresh library and compare the resulting VCD. -/
private def check (bench : Bench) (version : String) : IO (Nat × Outcome) := do
  let (text, names) ← IO.ofExcept (referenceSource bench)
  withDesign bench.label text fun dir => do
    let limits := bench.stopNs.map (fun n => Simulation.Limits.untilTime (.of n .ns))
    let trace ← IO.ofExcept (LeanVHDL.trace bench.source (imports := bench.imports)
      (limits := limits.getD {}))
    let lean ← IO.ofExcept (histories (← IO.ofExcept trace.waveforms))
    discard <| checkedGhdl dir #["-a", "--std=08", "fixture.vhdl"]
    let args := #["--elab-run", "--std=08", "bench", "--vcd=trace.vcd", "--assert-level=error"]
    let output ← checkedGhdl dir <| match bench.stopNs with
      | some n => args.push s!"--stop-time={n}ns"
      | none => args
    if (output.stdout ++ output.stderr).contains "--stop-delta" then
      throw (IO.userError (describe output))
    let mut reference ← IO.ofExcept (Vcd.parse (← IO.FS.readFile (dir / "trace.vcd")))
    for (probe, path) in names do
      let some history := reference[probe]? | throw (IO.userError s!"missing probe {probe}")
      if reference.contains path then throw (IO.userError s!"duplicate waveform {path}")
      reference := (reference.erase probe).insert path history
    return (lean.size, ← IO.ofExcept (compareHistories bench.label version lean reference))

/-- Run all selected testbenches and report every fixture failure in source order. -/
def run (version : String) (filter : String := "") : IO Unit := do
  let selected := cases.filter (·.label.contains filter)
  if selected.isEmpty then throw (IO.userError s!"no timed fixtures match '{filter}'")
  let mut failures := #[]
  for bench in selected do
    try
      let (count, outcome) ← check bench version
      let result := match outcome with
        | .matched => "matched"
        | .inverted => "matched with opposite initial transaction polarity"
        | .missed => "documented postponed wait discrepancy"
      let (lean, ghdl) := match outcome with
        | .matched => ("Matched", "Matched")
        | .inverted => ("Matched", "Inverted polarity")
        | .missed => ("Resumed", "Missed wakeup")
      Results.record "Timed" bench.label lean ghdl s!"{count} signals"
      IO.println s!"  {bench.label} ({count} signals): {result}"
    catch error =>
      failures := failures.push error.toString
  unless failures.isEmpty do
    throw (IO.userError (String.intercalate "\n\n" failures.toList))
  IO.println s!"Timed: {selected.length} fixtures checked."

end LeanVHDLTest.Differential.Timed
