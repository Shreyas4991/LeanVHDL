/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDLTest.Frontend.Parser

/-!
# Frontend test driver

The `frontend_tests` executable runs the parser and source reconstruction tests. Building
the driver also checks the Lean quotation and pretty-printing examples in the imported test
module.
-/

/-- Standalone entry point for the Frontend tests. -/
def main : IO Unit := LeanVHDL.VHDLFrontEnd.Tests.run
