/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Scalar
import LeanVHDLTest.Differential.Audit
import LeanVHDLTest.Differential.Declarations
import LeanVHDLTest.Differential.Behavior
import LeanVHDLTest.Differential.Hierarchy
import LeanVHDLTest.Differential.Netlist
import LeanVHDLTest.Differential.Timed

/-!
# Optional comparisons with GHDL

The suites check IEEE logic and arithmetic, semantic analysis, sequential behavior,
hierarchy elaboration, netlist outputs and timed histories. They are separate from the
self-contained regression runner. Only explicit calls to the suites invoke GHDL.
-/

namespace LeanVHDLTest.Differential

/-- Run all comparisons, stopping on a failed suite. -/
def run (version : String) : IO Unit := do
  Scalar.run
  Numeric.run version
  Audit.run version
  Declarations.run
  Behavior.run
  Hierarchy.run
  Netlist.run
  Timed.run version

end LeanVHDLTest.Differential
