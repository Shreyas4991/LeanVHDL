/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.CircuitIR.Netlist.Evaluate

/-!
# LeanVHDL command line

The `eval` command evaluates a combinational design from one or more files. It prints a
single binary vector on success and exits with an error for invalid inputs or designs
outside the supported subset.
-/

/-- Evaluate a top entity with a binary vector in flattened input port order. -/
def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "eval" :: top :: bits :: file :: rest =>
      let paths := (file :: rest).map System.FilePath.mk
      let checked ← LeanVHDL.CircuitIR.Netlist.compilePaths paths {entity := top}
      IO.println (← IO.ofExcept (checked.program.evalBits bits))
      return 0
    | _ =>
      IO.eprintln "usage: leanvhdl eval TOP BITS FILE [FILE ...]"
      return 2
  catch error =>
    IO.eprintln error
    return 1
