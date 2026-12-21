/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDLTest

/-!
# The LeanVHDL test command

The driver runs the native regression suites and the embedded VHDL-2008 source checks.
An explicit source root adds a second corpus to the same test run.
-/

/-- Accept the original `--stdlib` flag now that the bundled checks run by default. -/
def main (args : List String) : IO Unit := do
  let native := LeanVHDLTest.Results.collect "native" "" LeanVHDLTest.run
  match args with
  | [] | ["--stdlib"] => native
  | ["--stdlib", path] =>
    native
    LeanVHDLTest.StandardSources.runExternal path
  | _ => throw (IO.userError "usage: lake test [-- --stdlib [SOURCE_ROOT]]")
