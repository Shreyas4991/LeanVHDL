/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Scalar
import LeanVHDLTest.Differential.Fixed
import LeanVHDLTest.Differential.Floating
import LeanVHDLTest.Differential.Math
import LeanVHDLTest.Differential.Audit
import LeanVHDLTest.Differential.Declarations
import LeanVHDLTest.Differential.Behavior
import LeanVHDLTest.Differential.Hierarchy
import LeanVHDLTest.Differential.Netlist
import LeanVHDLTest.Differential.Language
import LeanVHDLTest.Differential.Timed
import LeanVHDLTest.Upstream.Analysis

/-!
# Optional comparisons with GHDL

The suites check IEEE logic and arithmetic, semantic analysis, sequential behavior,
hierarchy elaboration, netlist outputs and timed histories. They are separate from the
self-contained regression runner. Only explicit calls to the suites invoke GHDL.
-/

namespace LeanVHDLTest.Differential

/-- Use the same strict policy for statically detectable runtime errors
as the upstream runner, on small fixtures that do not need a checkout. -/
private def upstreamAnalysis : IO Unit := do
  for test in LeanVHDLTest.Upstream.Analysis.cases do
    withDesign test.label test.source fun dir => do
      LeanVHDLTest.Upstream.Analysis.check test
      let result ← ghdl dir #["-s", "--std=08", "-Werror=runtime-error", "fixture.vhdl"]
      unless (← accepted result) == test.valid do
        throw (IO.userError s!"expected acceptance={test.valid}\n{describe result}")
    Results.matched "Analysis" test.label (Results.acceptance test.valid)
  IO.println s!"Upstream analysis: {LeanVHDLTest.Upstream.Analysis.cases.length} GHDL comparisons passed."

/-- Run all comparisons, stopping on a failed suite. -/
def run (version : String) : IO Unit := do
  Scalar.run
  Numeric.run version
  FixedPoint.run version
  FloatingPoint.run
  MathPackages.run
  Audit.run version
  Declarations.run
  Behavior.run
  upstreamAnalysis
  Hierarchy.run
  Netlist.run
  Language.run version
  Timed.run version

end LeanVHDLTest.Differential
