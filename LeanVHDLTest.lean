/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDLTest.Frontend.Include
import LeanVHDLTest.Simulation.Clocked
import LeanVHDLTest.Simulation.Delay
import LeanVHDLTest.Simulation.Scalar
import LeanVHDLTest.Simulation.Scheduling
import LeanVHDLTest.Simulation.Sequential
import LeanVHDLTest.Simulation.Time
import LeanVHDLTest.Simulation.Viewer
import LeanVHDLTest.Standard.Index
import LeanVHDLTest.Standard.Sources
import LeanVHDL.VHDLFrontEnd.Tests
import LeanVHDL.ResolvedCore.Tests
import LeanVHDL.ResolvedCore.Tests.Semantic
import LeanVHDL.ResolvedCore.Tests.Behavior
import LeanVHDL.ResolvedCore.Tests.Concurrent
import LeanVHDL.CircuitIR.Netlist.Tests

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
  ClockedTests.run
  DelayTests.run
  SchedulingTests.run
  SequentialTests.run
  ViewerTests.run
  Include.run
  StandardSources.run
  StandardIndex.run

end LeanVHDLTest
