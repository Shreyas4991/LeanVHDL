/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDLTest.ResolvedCore.Scalar

/-!
# Scalar core test driver

The `resolved_core_tests` executable runs the declaration and scalar elaboration suites
together. It covers name visibility, logic operations, hierarchy construction and validation
of modified designs.
-/

/-- Standalone entry point for the ResolvedCore tests. -/
def main : IO Unit := LeanVHDL.ResolvedCore.Tests.run
