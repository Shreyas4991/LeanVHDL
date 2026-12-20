/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Tests
import LeanVHDL.ResolvedCore.Tests
import LeanVHDL.ResolvedCore.Tests.Semantic
import LeanVHDL.ResolvedCore.Tests.Behavior
import LeanVHDL.ResolvedCore.Tests.Concurrent
import LeanVHDL.CircuitIR.Netlist.Tests

/-!
# LeanVHDL regression suites

The test library brings the frontend, scalar core, semantic, behavioral, concurrent and
netlist suites together in `LeanVHDLTest.run`. Each suite is also available individually
through its own module.

`lake test` invokes the combined runner. The optional standard-library source check lives in
`LeanVHDLTest.StandardSources`.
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

end LeanVHDLTest
