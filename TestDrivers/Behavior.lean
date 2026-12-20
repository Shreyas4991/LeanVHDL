/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Tests.Behavior

/-!
# Behavioral analysis test driver

The `behavior_tests` executable runs the sequential behavior suite. In `--check` mode it
reports whether each supplied VHDL file passes the frontend and behavioral analyzer, one
result per file.
-/

/-- Run the suite or report acceptance for each independent design file. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then LeanVHDL.ResolvedCore.BehaviorTests.run
  else if args.head? == some "--check" then
    for path in args.tail do
      let source ← IO.FS.readFile path
      let accepted := match LeanVHDL.VHDLFrontEnd.parse .design source with
        | .error _ => false
        | .ok tree => match LeanVHDL.ResolvedCore.Semantic.Behavior.analyzeFiles [{name := path, tree}] with
          | .ok _ => true
          | .error _ => false
      IO.println (if accepted then "accept" else "reject")
  else throw (IO.userError "usage: behavior_tests [--check FILE ...]")
