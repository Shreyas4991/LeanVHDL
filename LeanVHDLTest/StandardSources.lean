/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.VHDLFrontEnd

/-!
# Standard library source tests

This suite exercises the frontend on VHDL-2008 source files from the STD and IEEE libraries.
It parses each file and compares the text recovered from its syntax tree with the decoded
source.

`lake test -- --stdlib` discovers the source tree through GHDL. A caller can also supply a
directory containing `std/v08` and `ieee2008`.
-/

namespace LeanVHDLTest.StandardSources

open System LeanVHDL.VHDLFrontEnd

/-- Locate GHDL's source tree. Installations with separate source packages can
supply this path explicitly, without installing a GHDL executable. -/
def discover : IO FilePath := do
  let config ← IO.Process.run { cmd := "ghdl", args := #["--disp-config"] }
  for line in config.splitOn "\n" do
    if line.startsWith "library directory:" then
      let directory := (line.drop "library directory:".length).trimAscii.toString
      return FilePath.mk directory / "src"
  throw (IO.userError "Cannot locate GHDL sources. Pass --stdlib followed by the source root.")

/-- Some IEEE distributions include Latin-1 characters in comments. Preserve
their code points when the original file is not valid UTF-8. -/
private def readSource (path : FilePath) : IO String := do
  let bytes ← IO.FS.readBinFile path
  if let some source := String.fromUTF8? bytes then
    return source
  return String.ofList (bytes.data.toList.map (fun b => Char.ofNat b.toNat))

/-- Discover library files in a stable order and reject missing or empty trees. -/
private def sources (dir : FilePath) : IO (Array FilePath) := do
  let entries ← dir.readDir
  let files := entries.filterMap fun entry =>
    if ["vhd", "vhdl"].contains (entry.path.extension.getD "").toLower then
      some entry.path
    else none
  if files.isEmpty then
    throw (IO.userError s!"No VHDL sources found in {dir}")
  return files.qsort (fun a b => a.toString < b.toString)

/-- Parse every file and verify that the concrete tree preserves all source text.
Report all failures before returning a failing exit status to Lake. -/
def run (root : FilePath) : IO Unit := do
  let files := (← sources (root / "std" / "v08")) ++ (← sources (root / "ieee2008"))
  let mut passed := 0
  for path in files do
    let source ← readSource path
    match parseDesignFile source with
    | .error d => IO.eprintln s!"{path}:{d.format source}"
    | .ok tree =>
      if tree.source != source then
        IO.eprintln s!"{path}: source reconstruction mismatch"
      else
        passed := passed + 1
  IO.println s!"VHDL-2008 library sources parsed and reconstructed: {passed}/{files.size}"
  unless passed == files.size do
    throw (IO.userError s!"{files.size - passed} library sources failed")

end LeanVHDLTest.StandardSources
