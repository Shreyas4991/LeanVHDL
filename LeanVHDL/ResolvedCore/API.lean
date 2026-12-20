/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Elaborate
import LeanVHDL.ResolvedCore.Validate

/-!
# Scalar elaboration entry points

The scalar API takes embedded syntax trees or named source files and produces a checked
design for a selected top. `elaborateAnalyzed` lets callers reuse one analysis for several
top-level selections.

`Diagnostic.format` combines the file name, source range and instance path when reporting an
error.
-/

namespace LeanVHDL.ResolvedCore

/-- Instantiate a previously analyzed scalar library and check the resulting core. -/
def elaborateAnalyzed (analysis : Analysis) (top : TopLevel) : Result CheckedDesign := do
  check (← elaborateAnalysisUnchecked analysis top)

/-- Resolve the reachable hierarchy and independently check all core invariants. -/
def elaborateFiles (files : List SourceFile) (top : TopLevel) : Result CheckedDesign := do
  elaborateAnalyzed (← analyze files) top

/-- Convenience entry point for embedded `vhdl ... end vhdl` definitions. -/
def elaborate (units : List VHDLFrontEnd.CST.Tree) (top : TopLevel) : Result CheckedDesign :=
  elaborateFiles (units.zipIdx.map fun (tree, index) =>
    { name := s!"embedded-{index}.vhdl", tree }) top

/-- Source-aware diagnostics, including hierarchical instance paths. -/
def Diagnostic.format (diagnostic : Diagnostic) (files : Array SourceFile) : String :=
  let source := (files[diagnostic.origin.source]?).map (·.name) |>.getD "<design>"
  let position := diagnostic.origin.span.map (fun span => s!":{span.start}-{span.stop}") |>.getD ""
  let path := if diagnostic.path.isEmpty then "" else s!" [{diagnostic.path}]"
  s!"{source}{position}{path}: {repr diagnostic.code}: {diagnostic.message}"

end LeanVHDL.ResolvedCore
