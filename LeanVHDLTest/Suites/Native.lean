/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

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

/-- Run every self-contained suite in order. A failing check propagates to Lake. -/
def run : IO Unit := do
  LeanVHDL.VHDLFrontEnd.Tests.run
  LeanVHDL.ResolvedCore.Tests.run
  LeanVHDL.ResolvedCore.SemanticTests.run
  LeanVHDL.ResolvedCore.BehaviorTests.run
  LeanVHDL.ResolvedCore.ConcurrentTests.run
  LeanVHDL.CircuitIR.Netlist.Tests.run
  TimeTests.run
  SimulationTests.run
  ArrayTests.run
  RecordTests.run
  AggregateTests.run
  SignalTests.run
  GenericTests.run
  SubprogramTests.run
  ClockedTests.run
  CommandLineTests.run
  DelayTests.run
  ExportTests.run
  MessageTests.run
  TerminationTests.run
  SchedulingTests.run
  ComparisonTests.run
  SequentialTests.run
  ViewerTests.run
  Include.run
  StandardSources.run
  StandardIndex.run
  StandardBootstrap.run
  StandardTextIO.run
  StandardLogic.run
  StandardNumeric.run
  NumericFamilies.run
  FixedTests.run
  FloatingTests.run
  MathTests.run
  Conformance.run
  Upstream.Analysis.run
  Upstream.Grammar.run
  Upstream.Semantics.run

end LeanVHDLTest
