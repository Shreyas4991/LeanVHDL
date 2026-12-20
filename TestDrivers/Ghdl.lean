/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.All

/-!
# Optional GHDL test driver

The driver runs all differential checks or a single suite. The concurrent suite
accepts a case-name filter and a bound on parallel GHDL invocations. The executable
reports the reference compiler version so a comparison can be reproduced.
-/

open LeanVHDLTest.Differential

/-- Command syntax printed for help and invalid invocations. -/
private def usage : String :=
  "usage: lake exe ghdl_tests [scalar|semantic|behavior|netlist|concurrent " ++
  "[--filter TEXT] [--jobs N]]"

/-- Parse hierarchy options before starting any external tools. -/
private def concurrentArgs : List String → String → Nat → Except String (IO Unit)
  | [], pattern, jobs => .ok (Hierarchy.run pattern jobs)
  | "--filter" :: pattern :: more, _, jobs => concurrentArgs more pattern jobs
  | "--jobs" :: value :: more, pattern, _ => do
    let some jobs := value.toNat? | throw "--jobs requires a positive integer"
    if jobs == 0 then throw "--jobs requires a positive integer"
    concurrentArgs more pattern jobs
  | _, _, _ => .error usage

/-- Resolve the requested suite without loading the external simulator. -/
private def selectSuite : List String → Except String (IO Unit)
  | [] => .ok LeanVHDLTest.Differential.run
  | ["scalar"] => .ok Scalar.run
  | ["semantic"] => .ok Declarations.run
  | ["behavior"] => .ok Behavior.run
  | ["netlist"] => .ok Netlist.run
  | "concurrent" :: options => concurrentArgs options "" 4
  | _ => .error usage

/-- Probe GHDL once so a missing executable gives a single actionable error. -/
private def version : IO String := do
  let output ← try
    ghdl (← IO.currentDir) #["--version"]
  catch e =>
    throw (IO.userError s!"Optional comparisons require ghdl on PATH. {e}")
  unless output.exitCode == 0 do throw (IO.userError (describe output))
  return (output.stdout.splitOn "\n").headD "GHDL"

/-- Return a failing status for missing tools, mismatches and invalid arguments. -/
def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  match selectSuite args with
  | .error message =>
    IO.eprintln message
    return 2
  | .ok suite =>
    try
      IO.println (← version)
      suite
      return 0
    catch error =>
      IO.eprintln error
      return 1
