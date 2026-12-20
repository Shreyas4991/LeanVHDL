/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Basic
import LeanVHDL.VHDLFrontEnd.File
import LeanVHDL.VHDLFrontEnd.Parser

/-!
# VHDL design files

Source files connect the frontend to the analyzer. A parsed file retains its name for
diagnostics and its logical library for resolving design units. The same reader handles
user designs and the standard library.
-/

namespace LeanVHDL.ResolvedCore.SourceFile

/-- Read a design using the same character encoding as VHDL file quotations. -/
abbrev readText := VHDLFrontEnd.readSourceText

/-- Parse a design in the given logical library. Syntax errors include the file name,
line and column in the decoded text. -/
def ofText (name text : String) (library : String := "work") : Except String SourceFile := do
  match VHDLFrontEnd.parseDesignFile text with
  | .ok tree => return {name, tree, library}
  | .error d => throw s!"{name}:{d.format text}"

/-- Read a VHDL design from disk and report syntax errors to the caller. -/
def read (path : System.FilePath) (library : String := "work") : IO SourceFile := do
  IO.ofExcept (ofText path.toString (← readText path) library)

/-- Format diagnostics against the original source text, using the top entity
as context when a diagnostic has no source location. -/
def formatDiagnostics (files : List SourceFile) (top : String) (errors : Diagnostics) : String :=
  let messages := errors.map fun d =>
    match files[d.origin.source]?, d.origin.span with
    | some file, some span =>
      let detail : VHDLFrontEnd.Diagnostic := {offset := span.start, message := d.message}
      s!"{file.name}:{detail.format file.tree.source}"
    | _, _ => s!"{top}: {d.message}"
  String.intercalate "\n" messages

end LeanVHDL.ResolvedCore.SourceFile
