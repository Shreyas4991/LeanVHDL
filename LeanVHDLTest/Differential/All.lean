/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Scalar
import LeanVHDLTest.Differential.Declarations
import LeanVHDLTest.Differential.Behavior
import LeanVHDLTest.Differential.Hierarchy
import LeanVHDLTest.Differential.Netlist

/-!
# Optional comparisons with GHDL

The five suites check IEEE 1164 logic, semantic analysis, sequential behavior,
hierarchy elaboration and settled netlist outputs. They are separate from the
self-contained regression runner. Only explicit calls to the suites invoke GHDL.
-/

namespace LeanVHDLTest.Differential

/-- Run all comparisons, stopping on a failed suite. -/
def run : IO Unit := do
  Scalar.run
  Declarations.run
  Behavior.run
  Hierarchy.run
  Netlist.run

end LeanVHDLTest.Differential
