/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Tests.Semantic

/-!
# Semantic analysis test driver

The `semantic_tests` executable runs the declaration, type and expression tests
independently of the statement and hierarchy suites.
-/

/-- Standalone entry point for the Semantic tests. -/
def main : IO Unit := LeanVHDL.ResolvedCore.SemanticTests.run
