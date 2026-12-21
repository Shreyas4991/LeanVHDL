/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Elaborate
import LeanVHDL.ResolvedCore.Semantic.Concurrent.Validate

/-!
# Checked hierarchy construction

The public elaboration functions turn named source files or a previously analyzed program
into a `CheckedDesign`. They validate the concurrent program, instantiate the selected
hierarchy, discover signal drivers and check the resulting design.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

def elaborateProgram (program : Program) (top : Top) (limits : Limits := {}) : Result CheckedDesign := do
  validateProgram program
  let design ← elaborateHierarchy program top limits
  let drivers ← discoverDrivers design
  checkDesign {design with drivers}

/-- Analyze and elaborate a previously indexed design. This preserves the package
environment chosen by `indexFiles` or `indexStandardFiles` and the original source IDs. -/
def elaborateIndex (index : Units.Index) (top : Top) (limits : Limits := {}) :
    Result CheckedDesign := do
  let library ← Semantic.analyzeIndex index
  let checked ← Behavior.analyzeLibrary library
  elaborateProgram (← analyzeBehavior checked.program) top limits

/-- Index ordinary design files against the built-in interfaces and elaborate the top. -/
def elaborateFiles (files : List SourceFile) (top : Top) (limits : Limits := {}) :
    Result CheckedDesign := do
  elaborateIndex (← indexFiles files) top limits

end LeanVHDL.ResolvedCore.Semantic.Concurrent
