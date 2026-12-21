/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import Lean

/-!
# Library import coverage

The two library roots list every module in their respective source directories.
`lake exe mk_all` regenerates these files in module-name order. Adding `--check`
reports stale or missing roots without modifying the checkout.
-/

open System

/-- Derive imports from source paths. An empty tree indicates that the command
was run from the wrong directory and must never erase the corresponding root. -/
private def importsFor (root : FilePath) : IO String := do
  let files ← root.walkDir
  let mut imports := #[]
  for file in files do
    unless file.extension == some "lean" do continue
    let name := String.intercalate "." (file.withExtension "").components
    imports := imports.push s!"import {name}\n"
  if imports.isEmpty then throw (IO.userError s!"no Lean sources under {root}")
  return String.join (imports.toList.mergeSort)

/-- Return nonzero when a root needed regeneration, including in check mode. -/
def main (args : List String) : IO UInt32 := do
  unless args.isEmpty || args == ["--check"] do
    IO.eprintln "usage: lake exe mk_all [--check]"
    return 2
  let mut changed := false
  for root in ["LeanVHDL", "LeanVHDLTest"] do
    let target : FilePath := root ++ ".lean"
    let expected ← importsFor root
    if ← target.pathExists then
      if (← IO.FS.readFile target) == expected then continue
    changed := true
    if args.isEmpty then
      IO.println s!"Updating {target}"
      IO.FS.writeFile target expected
    else
      IO.eprintln s!"{target} is stale. Run lake exe mk_all."
  if changed then return 1
  IO.println "No update necessary"
  return 0
