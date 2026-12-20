/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.CircuitIR.Netlist.Tests

/-!
# Boolean netlist test driver

The driver runs the extraction suite and retains the original `--eval` interface for
callers that evaluate a single design file. Both commands use the library evaluator.
-/

/-- Run the tests or evaluate one vector in port order. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => LeanVHDL.CircuitIR.Netlist.Tests.run
  | ["--eval", top, bits, path] =>
    let checked ← LeanVHDL.CircuitIR.Netlist.compilePaths [path] {entity := top}
    IO.println (← IO.ofExcept (checked.program.evalBits bits))
  | _ => throw (IO.userError "usage: netlist_tests [--eval TOP BITS SOURCE.vhdl]")
