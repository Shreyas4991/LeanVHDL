/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.Differential.Behavior
import LeanVHDLTest.Differential.Composite
import LeanVHDLTest.Differential.Declarations
import LeanVHDLTest.Differential.Language
import LeanVHDLTest.Differential.Nvc
import LeanVHDLTest.Differential.Resolved
import LeanVHDLTest.Differential.Synthesis
import LeanVHDLTest.Simulation.ClockDomains
import LeanVHDLTest.Simulation.FIFOChain.Bench
import LeanVHDLTest.Simulation.GenericTypes
import LeanVHDLTest.Simulation.Pipeline.Programs
import LeanVHDLTest.Simulation.SharedMemory.Bench
import LeanVHDLTest.Simulation.UART.Frames
import LeanVHDLTest.Standard.Extrema

/-!
# Comparing LeanVHDL, GHDL and NVC

The three simulators receive the same designs and testbenches. Analysis cases
compare acceptance, self-checking designs require a final report, and circuit
tests retain every sample so any pair of tools can be compared directly.
-/

namespace LeanVHDLTest.Differential.ThreeWay

open LeanVHDL.ResolvedCore Nvc

/-- One fixture, with the original vector order for tracing mismatches. -/
private structure Row where
  /-- Test group in the published comparison. -/
  suite : String
  /-- Unique name within the group. -/
  test : String
  /-- Checked native outcome. -/
  lean : Observation
  /-- Independent reference outcome. -/
  ghdl : Observation
  /-- Independent NVC outcome. -/
  nvc : Observation
  /-- Ordered input vectors, empty for unsampled fixtures. -/
  inputs : List String := []
  deriving Lean.ToJson

/-- Add NVC to an already checked analysis or self-checking simulation. -/
private def record (rows : IO.Ref (Array Row)) (suite label source : String)
    (top : Option String) (native reference : String) : IO Unit := do
  let observed ← observe label source top
  rows.modify (·.push {
    suite, test := label, lean := {status := native},
    ghdl := {status := reference}, nvc := observed})

/-- Check the native diagnostic stage as well as overall acceptance. -/
private def analysis (rows : IO.Ref (Array Row)) (suite : String) (cases : List Fixture)
    (check : List SourceFile → Result α) : IO Unit := do
  IO.println s!"Comparing {suite} ({cases.length} fixtures)"
  for f in cases do
    let native := (← f.checkLean check).isSome
    let reference ← withDesign f.label f.source fun dir => do accepted (← analyze dir)
    record rows suite f.label f.source none (Results.acceptance native) (Results.acceptance reference)

/-- Reuse the native assertions and version-specific GHDL checks for each design. -/
private def designs (rows : IO.Ref (Array Row)) (version suite : String)
    (cases : List Composite.Case) : IO Unit := do
  IO.println s!"Comparing {suite} ({cases.length} fixtures)"
  for test in cases do
    let (native, reference, _) ← CompositeChecks.compareCase version suite test
    let top := if test.expected matches .reject _ then none else some "bench"
    record rows suite test.label test.source top native reference

/-- Retain all outputs, including extra or missing external samples. -/
private def circuit (rows : IO.Ref (Array Row)) (suite label : String)
    (name : String) (tree : LeanVHDL.VHDLFrontEnd.CST.Tree) (bench : String)
    (inputs : List String) : IO Unit := do
  let native ← LeanVHDLTest.Synthesis.simulateSamples name tree bench inputs.length
  let reference ← withDesign label tree.source fun dir => Synthesis.simulateBench name bench dir
  let nvc ← observe label tree.source (some "bench") (some bench)
  let observed : Observation := match reference with
    | some values => {status := "Samples", values}
    | none => {status := "Compiler crash"}
  rows.modify (·.push {
    suite, test := label, inputs,
    lean := {status := "Samples", values := native}, ghdl := observed, nvc})

/-- Include both the original pad and the explicitly released control. -/
private def circuits (rows : IO.Ref (Array Row)) : IO Unit := do
  for f in LeanVHDLTest.Synthesis.fixtures do
    circuit rows "Synthesis" f.name f.name f.source f.bench f.vectors
  for b in ← ResolvedRTL.benches do
    let label := if b.checkInitialDrive then b.name ++ " (initial U)" else b.name
    circuit rows "Resolved" label b.name b.tree b.source b.inputs

/-- Run serially and publish only after every fixture has an observation. -/
def run : IO Unit := do
  let nvc ← Nvc.version
  let version ← ghdlVersion
  let rows ← IO.mkRef #[]
  analysis rows "Declarations" Declarations.cases Semantic.analyzeFiles
  analysis rows "Behavior" Behavior.cases Semantic.Behavior.analyzeFiles
  designs rows version "Extrema" Extrema.cases
  IO.println "Comparing language fixtures"
  Language.compareAll version (record rows "Language")
  designs rows version "GenericTypes" GenericTypes.cases
  designs rows version "ClockDomains" ClockDomains.cases
  designs rows version "SharedMemory" (← SharedMemory.cases)
  designs rows version "Pipeline" (← Pipeline.cases)
  designs rows version "FIFOChain" FIFOChain.cases
  designs rows version "UART" UART.cases
  IO.println "Comparing circuit sample streams"
  circuits rows
  let compiler := Lean.Json.mkObj [("ghdl", .str version), ("nvc", .str nvc)]
  let data ← rows.get
  Results.save "nvc" compiler (Lean.toJson data)
  IO.println s!"Recorded {data.size} three-way comparisons."

end LeanVHDLTest.Differential.ThreeWay
