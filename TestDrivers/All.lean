/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDLTest
import LeanVHDLTest.StandardSources

/-!
# The LeanVHDL test command

The driver for `lake test` runs the native regression suites and optionally checks the
VHDL-2008 standard library sources. The `--stdlib` argument selects the additional checks
and accepts an optional path to the source tree.
-/

open LeanVHDLTest

/-- Always run the native suites, even on cached builds. The optional source
corpus can come from the installed GHDL or an explicit source directory. -/
def main (args : List String) : IO Unit := do
  let corpus ← match args with
    | [] => pure none
    | ["--stdlib"] => some <$> StandardSources.discover
    | ["--stdlib", path] => pure (some (System.FilePath.mk path))
    | _ => throw (IO.userError "usage: lake test [-- --stdlib [SOURCE_ROOT]]")
  LeanVHDLTest.run
  if let some root := corpus then
    StandardSources.run root
