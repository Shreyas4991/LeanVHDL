/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Sources
import LeanVHDL.ResolvedCore.Source

/-!
# VHDL-2008 standard library regressions

The suite checks the contents and logical libraries of the embedded source catalog.
Every design file must parse and reproduce its decoded text exactly. An optional
second source tree can exercise the same checks against a different distribution.
-/

namespace LeanVHDLTest.StandardSources

open System LeanVHDL.ResolvedCore

/-- A parser input with an optional expected tree from a Lean quotation. -/
private structure Fixture where
  /-- Source label used when reporting a failure. -/
  name : String
  /-- Decoded text of the entire design file. -/
  text : String
  /-- Compiled tree for bundled sources. External sources only require a round trip. -/
  expected : Option LeanVHDL.VHDLFrontEnd.CST.Tree := none

/-- Reparse reconstructed quotations and compare the entire tree. External sources
are checked against their decoded text without requiring the same package versions. -/
private def check (entries : List Fixture) : IO Unit := do
  let mut passed := 0
  for ⟨name, text, expected⟩ in entries do
    match LeanVHDL.VHDLFrontEnd.parseDesignFile text with
    | .error d => IO.eprintln s!"{name}:{d.format text}"
    | .ok tree =>
      if text.trimAscii.isEmpty || tree.source != text then
        IO.eprintln s!"{name}: empty file or source reconstruction mismatch"
      else if expected.any (· != tree) then
        IO.eprintln s!"{name}: quotation differs from the parsed syntax tree"
      else
        passed := passed + 1
  IO.println s!"VHDL-2008 library sources parsed and reconstructed: {passed}/{entries.length}"
  unless passed == entries.length do
    throw (IO.userError s!"{entries.length - passed} library sources failed")

/-- Require distinct names and the expected count in each logical library. -/
def run : IO Unit := do
  unless Standard.sources.length == 29 do
    throw (IO.userError "expected 29 VHDL-2008 library sources")
  let names := Standard.sources.map (·.name)
  unless names.eraseDups.length == names.length do
    throw (IO.userError "duplicate standard library source names")
  for (library, dir, count) in [("std", "std/v08/", 5), ("ieee", "ieee2008/", 24)] do
    let entries := Standard.sources.filter (·.library == library)
    unless entries.length == count && entries.all (·.name.startsWith dir) do
      throw (IO.userError s!"expected {count} {library} sources under {dir}")
  check (Standard.sources.map fun file => ⟨file.name, file.tree.source, some file.tree⟩)

/-- Collect an external library in stable path order, rejecting empty directories. -/
private def readLibrary (dir : FilePath) : IO (List Fixture) := do
  let entries ← dir.readDir
  let files := entries.filterMap fun entry =>
    if ["vhd", "vhdl"].contains (entry.path.extension.getD "").toLower then
      some entry.path
    else none
  if files.isEmpty then
    throw (IO.userError s!"No VHDL sources found in {dir}")
  let paths := files.qsort (fun a b => a.toString < b.toString)
  paths.toList.mapM fun path => do
    return {name := path.toString, text := ← SourceFile.readText path}

/-- Check an additional source tree without consulting a simulator installation. -/
def runExternal (root : FilePath) : IO Unit := do
  let std ← readLibrary (root / "std" / "v08")
  let ieee ← readLibrary (root / "ieee2008")
  check (std ++ ieee)

end LeanVHDLTest.StandardSources
