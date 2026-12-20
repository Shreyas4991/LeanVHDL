/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.CircuitIR.Netlist.Tests

/-!
# Boolean netlist test driver

The `netlist_tests` executable runs the extraction suite and evaluates individual designs
for comparison with GHDL. Its `--eval` mode accepts a top name, an input bit string and a
source file and prints the output bits in port order.
-/

/-- Standalone entry point for the Netlist tests. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then LeanVHDL.CircuitIR.Netlist.Tests.run
  else if args[0]? == some "--eval" && args.length == 4 then
    let text ← IO.FS.readFile args[3]!
    let checked ← LeanVHDL.CircuitIR.Netlist.Tests.compile text args[1]!
    let p := checked.program
    let bits := args[2]!.toList.toArray
    unless bits.size == p.inputs.size && bits.all (fun b => b == '0' || b == '1') do
      throw (IO.userError "input bit string has wrong width or alphabet")
    let output := p.eval (fun i => bits[i]! == '1')
    IO.println (String.ofList ((List.finRange p.outputs.size).map
      (fun i => if output i then '1' else '0')))
  else throw (IO.userError "usage: netlist_tests [--eval TOP BITS SOURCE.vhdl]")
