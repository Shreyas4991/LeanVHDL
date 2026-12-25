/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.All
import LeanVHDLTest.Differential.Resolved
import LeanVHDLTest.Differential.Synthesis
import LeanVHDLTest.Differential.Upstream.RTL
import LeanVHDLTest.Differential.Upstream.Unsigned
import LeanVHDLTest.Differential.Upstream.Vests
import LeanVHDLTest.Simulation.ClockDomains
import LeanVHDLTest.Simulation.Collisions
import LeanVHDLTest.Simulation.FIFOChain.Bench
import LeanVHDLTest.Simulation.Pipeline.Programs
import LeanVHDLTest.Simulation.Powers
import LeanVHDLTest.Simulation.SharedMemory.Bench
import LeanVHDLTest.Simulation.UART.Frames

/-!
# Optional GHDL test driver

The driver runs all differential checks or a single suite. The timed and concurrent
suites accept a case-name filter. Concurrent checks also accept a job limit. The executable
reports the reference compiler version so a comparison can be reproduced.
-/

open LeanVHDLTest.Differential

/-- Command syntax printed for help and invalid invocations. -/
private def usage : String :=
  "usage: lake exe ghdl_tests [scalar|numeric|fixed|float|math|audit|composites|scheduling|upstream (rtl|ieee-unsigned|ieee-fixed|ieee-float|ieee-math) ROOT|upstream exploratory ROOT [--filter BENCH]|" ++
  "upstream (syntax|vests|vests-files|vests-config|ieee|ieee-length|ieee-bit|ieee-bit-length) ROOT REPORT|" ++
  "semantic|behavior|language|netlist|resolved|synthesis [--filter TEXT]|timed [--filter TEXT]|" ++
  "concurrent [--filter TEXT] [--jobs N]]"

/-- Parse hierarchy options before starting any external tools. -/
private def concurrentArgs : List String → String → Nat → Except String (IO Unit)
  | [], pattern, jobs => .ok (Hierarchy.run pattern jobs)
  | "--filter" :: pattern :: more, _, jobs => concurrentArgs more pattern jobs
  | "--jobs" :: value :: more, pattern, _ => do
    let some jobs := value.toNat? | throw "--jobs requires a positive integer"
    if jobs == 0 then throw "--jobs requires a positive integer"
    concurrentArgs more pattern jobs
  | _, _, _ => .error usage

/-- Resolve the requested suite without loading the external simulator. -/
private def selectSuite : List String → Except String (String → IO Unit)
  | [] => .ok LeanVHDLTest.Differential.run
  | ["scheduling"] => .ok fun version => do
    CompositeChecks.run version "Scheduling" LeanVHDLTest.Collisions.cases
    CompositeChecks.run version "Powers" LeanVHDLTest.Powers.cases
    CompositeChecks.run version "ClockDomains" LeanVHDLTest.ClockDomains.cases
    CompositeChecks.run version "SharedMemory" (← LeanVHDLTest.SharedMemory.cases)
    CompositeChecks.run version "Pipeline" (← LeanVHDLTest.Pipeline.cases)
    CompositeChecks.run version "FIFOChain" LeanVHDLTest.FIFOChain.cases
    CompositeChecks.run version "UART" LeanVHDLTest.UART.cases
  | ["upstream", "rtl", root] => .ok fun version => do
    CompositeChecks.run version "GenericTypes" LeanVHDLTest.GenericTypes.cases
    Upstream.RTL.run version root
  | ["upstream", "syntax", root, report] => .ok (fun _ => Upstream.scan root report)
  | ["upstream", "vests-files", root, report] =>
    .ok (fun _ => Upstream.vestsFiles root report)
  | ["upstream", "vests-config", root, report] =>
    .ok (fun _ => Upstream.vestsConfigurations root report)
  | ["upstream", "vests", root, report] => .ok (fun _ => Upstream.vests root report)
  | ["upstream", "exploratory", root, "--filter", bench] =>
    .ok (fun _ => Upstream.exploratory root (some bench))
  | ["upstream", "exploratory", root] => .ok (fun _ => Upstream.exploratory root)
  | ["upstream", "ieee-math", root] => .ok (fun _ => Upstream.ieeeMath root)
  | ["upstream", "ieee-float", root] => .ok (fun _ => Upstream.ieeeFloat root)
  | ["upstream", "ieee-fixed", root] => .ok (fun _ => Upstream.ieeeFixed root)
  | ["upstream", "ieee-unsigned", root] => .ok (fun _ => Upstream.ieeeUnsigned root)
  | ["upstream", "ieee", root, report] => .ok (fun _ => Upstream.ieee root report)
  | ["upstream", "ieee-bit", root, report] => .ok (fun _ => Upstream.ieee root report false true)
  | ["upstream", "ieee-bit-length", root, report] => .ok (fun _ => Upstream.ieee root report true true)
  | ["upstream", "ieee-length", root, report] => .ok (fun _ => Upstream.ieee root report true)
  | ["scalar"] => .ok (fun _ => Scalar.run)
  | ["numeric"] => .ok Numeric.run
  | ["fixed"] => .ok FixedPoint.run
  | ["math"] => .ok (fun _ => MathPackages.run)
  | ["float"] => .ok (fun _ => FloatingPoint.run)
  | ["audit"] => .ok Audit.run
  | ["composites"] => .ok fun version => do
    Audit.composites version
    CompositeChecks.run version "Subprograms" LeanVHDLTest.SubprogramTests.cases
  | ["semantic"] => .ok (fun _ => Declarations.run)
  | ["language"] => .ok Language.run
  | ["behavior"] => .ok (fun _ => Behavior.run)
  | ["resolved"] => .ok (fun _ => ResolvedRTL.run)
  | ["netlist"] => .ok (fun _ => Netlist.run)
  | ["synthesis"] => .ok (fun _ => LeanVHDLTest.Differential.Synthesis.run)
  | ["synthesis", "--filter", pattern] =>
    .ok (fun _ => LeanVHDLTest.Differential.Synthesis.run pattern)
  | ["timed"] => .ok (fun v => Timed.run v)
  | ["timed", "--filter", pattern] => .ok (fun v => Timed.run v pattern)
  | "concurrent" :: options => do
    let run ← concurrentArgs options "" 2
    return fun _ => run
  | _ => .error usage

/-- Probe GHDL once so a missing executable gives a single actionable error. -/
private def version : IO String := do
  let output ← try
    ghdl (← IO.currentDir) #["--version"]
  catch e =>
    throw (IO.userError s!"Optional comparisons require ghdl on PATH. {e}")
  unless output.exitCode == 0 do throw (IO.userError (describe output))
  return String.intercalate "\n" ((output.stdout.splitOn "\n").take 3)

/-- Return a failing status for missing tools, mismatches and invalid arguments. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  match selectSuite args with
  | .error message =>
    IO.eprintln message
    return 2
  | .ok suite =>
    try
      let compiler ← version
      IO.println compiler
      match args with
      | [] => LeanVHDLTest.Results.collect "local" compiler (suite compiler)
      | ["language"] => LeanVHDLTest.Results.collect "language" compiler (suite compiler)
      | ["composites"] => LeanVHDLTest.Results.collect "composites" compiler (suite compiler)
      | ["scheduling"] => LeanVHDLTest.Results.collect "scheduling" compiler (suite compiler)
      | ["upstream", name, _] => LeanVHDLTest.Results.collect name compiler (suite compiler)
      | _ => suite compiler
      return 0
    catch error =>
      IO.eprintln error
      return 1
