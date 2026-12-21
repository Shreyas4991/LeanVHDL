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
  {label := "gray code", source := Arrays.GrayCode.source},
  {label := "scratchpad", source := Arrays.Scratchpad.source},
  {label := "counter", source := Sequential.Counter.source, stopNs := some 50},
  {label := "controller", source := Sequential.Controller.source, stopNs := some 40},
  {label := "alu", source := Sequential.ALU.bench, imports := [Sequential.ALU.operations]}
]

/-- Analyze the quoted sources in a fresh library and compare the resulting VCD. -/
private def check (bench : Bench) (version : String) : IO (Nat × Outcome) :=
  let text := String.intercalate "\n" ((bench.imports ++ [bench.source]).map (·.source))
  withDesign bench.label text fun dir => do
    let limits := bench.stopNs.map (fun n => Simulation.Limits.untilTime (.of n .ns))
    let trace ← IO.ofExcept (LeanVHDL.trace bench.source (imports := bench.imports)
      (limits := limits.getD {}))
    let lean ← IO.ofExcept (histories trace)
    discard <| checkedGhdl dir #["-a", "--std=08", "fixture.vhdl"]
    let args := #["--elab-run", "--std=08", "bench", "--vcd=trace.vcd", "--assert-level=error"]
    let output ← checkedGhdl dir <| match bench.stopNs with
      | some n => args.push s!"--stop-time={n}ns"
      | none => args
    if (output.stdout ++ output.stderr).contains "--stop-delta" then
      throw (IO.userError (describe output))
    let reference ← IO.ofExcept (Vcd.parse (← IO.FS.readFile (dir / "trace.vcd")))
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
      IO.println s!"  {bench.label} ({count} signals): {result}"
    catch error =>
      failures := failures.push error.toString
  unless failures.isEmpty do
    throw (IO.userError (String.intercalate "\n\n" failures.toList))
  IO.println s!"Timed: {selected.length} fixtures checked."

end LeanVHDLTest.Differential.Timed
