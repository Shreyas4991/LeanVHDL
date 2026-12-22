/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Results
import LeanVHDLTest.CircuitIR.Netlist
import LeanVHDLTest.Frontend.Include
import LeanVHDLTest.Frontend.Parser
import LeanVHDLTest.ResolvedCore.Behavior
import LeanVHDLTest.ResolvedCore.Concurrent
import LeanVHDLTest.ResolvedCore.Scalar
import LeanVHDLTest.ResolvedCore.Semantic
import LeanVHDLTest.Simulation.Aggregates
import LeanVHDLTest.Simulation.Arrays
import LeanVHDLTest.Simulation.Clocked
import LeanVHDLTest.Simulation.CommandLine
import LeanVHDLTest.Simulation.Comparison
import LeanVHDLTest.Simulation.Delay
import LeanVHDLTest.Simulation.Export
import LeanVHDLTest.Simulation.Messages
import LeanVHDLTest.Simulation.Generics
import LeanVHDLTest.Simulation.Force
import LeanVHDLTest.Simulation.Storage
import LeanVHDLTest.Simulation.Guards
import LeanVHDLTest.Simulation.Subprograms
import LeanVHDLTest.Simulation.Records
import LeanVHDLTest.Simulation.Scalar
import LeanVHDLTest.Simulation.Scheduling
import LeanVHDLTest.Simulation.Sequential
import LeanVHDLTest.Simulation.Signals
import LeanVHDLTest.Simulation.Termination
import LeanVHDLTest.Simulation.Time
import LeanVHDLTest.Simulation.Viewer
import LeanVHDLTest.Standard.Bootstrap
import LeanVHDLTest.Standard.Index
import LeanVHDLTest.Standard.Logic
import LeanVHDLTest.Standard.Conformance
import LeanVHDLTest.Standard.Numeric
import LeanVHDLTest.Standard.NumericFamilies
import LeanVHDLTest.Standard.Fixed
import LeanVHDLTest.Standard.Floating
import LeanVHDLTest.Standard.Math
import LeanVHDLTest.Standard.Sources
import LeanVHDLTest.Standard.TextIO
import LeanVHDLTest.Upstream.Analysis
import LeanVHDLTest.Upstream.Grammar
import LeanVHDLTest.Upstream.Semantics

/-!
# LeanVHDL regression suites

The test library runs the frontend, scalar core, semantic, behavioral, concurrent,
simulation and netlist suites together with checks for external files and the bundled VHDL-2008
sources. `LeanVHDLTest.run` invokes every suite. Each suite also has its own module.
-/

namespace LeanVHDLTest

/-- Pair each entry point with its source module for the native test report. -/
private def suites : List (String × IO Unit) := [
  ("Frontend.Parser", LeanVHDL.VHDLFrontEnd.Tests.run),
  ("ResolvedCore.Scalar", LeanVHDL.ResolvedCore.Tests.run),
  ("ResolvedCore.Semantic", LeanVHDL.ResolvedCore.SemanticTests.run),
  ("ResolvedCore.Behavior", LeanVHDL.ResolvedCore.BehaviorTests.run),
  ("ResolvedCore.Concurrent", LeanVHDL.ResolvedCore.ConcurrentTests.run),
  ("CircuitIR.Netlist", LeanVHDL.CircuitIR.Netlist.Tests.run),
  ("Simulation.Time", TimeTests.run),
  ("Simulation.Scalar", SimulationTests.run),
  ("Simulation.Arrays", ArrayTests.run),
  ("Simulation.Records", RecordTests.run),
  ("Simulation.Aggregates", AggregateTests.run),
  ("Simulation.Signals", SignalTests.run),
  ("Simulation.Guards", GuardTests.run),
  ("Simulation.Force", ForceTests.run),
  ("Simulation.Storage", StorageTests.run),
  ("Simulation.Generics", GenericTests.run),
  ("Simulation.Subprograms", SubprogramTests.run),
  ("Simulation.Clocked", ClockedTests.run),
  ("Simulation.CommandLine", CommandLineTests.run),
  ("Simulation.Delay", DelayTests.run),
  ("Simulation.Export", ExportTests.run),
  ("Simulation.Messages", MessageTests.run),
  ("Simulation.Termination", TerminationTests.run),
  ("Simulation.Scheduling", SchedulingTests.run),
  ("Simulation.Comparison", ComparisonTests.run),
  ("Simulation.Sequential", SequentialTests.run),
  ("Simulation.Viewer", ViewerTests.run),
  ("Frontend.Include", Include.run),
  ("Standard.Sources", StandardSources.run),
  ("Standard.Index", StandardIndex.run),
  ("Standard.Bootstrap", StandardBootstrap.run),
  ("Standard.TextIO", StandardTextIO.run),
  ("Standard.Logic", StandardLogic.run),
  ("Standard.Numeric", StandardNumeric.run),
  ("Standard.NumericFamilies", NumericFamilies.run),
  ("Standard.Fixed", FixedTests.run),
  ("Standard.Floating", FloatingTests.run),
  ("Standard.Math", MathTests.run),
  ("Standard.Conformance", Conformance.run),
  ("Upstream.Analysis", Upstream.Analysis.run),
  ("Upstream.Grammar", Upstream.Grammar.run),
  ("Upstream.Semantics", Upstream.Semantics.run)]

/-- Run every self-contained suite in order. A failing check propagates to Lake. -/
def run : IO Unit := do
  for (name, check) in suites do
    check
    Results.record "Native" name "Passed"

end LeanVHDLTest
