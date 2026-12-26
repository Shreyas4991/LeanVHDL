/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.Differential.ThreeWay

/-!
# Optional three-simulator test driver

Run the shared fixtures and write the observations to `.lake/test-results/nvc.json`.
-/

/-- Collect the live results used by the NVC comparison tables. -/
def main : IO Unit :=
  LeanVHDLTest.Differential.ThreeWay.run
