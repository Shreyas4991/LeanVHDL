/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.VHDLFrontEnd.Elab
import LeanVHDL.Simulation
import LeanVHDL.CircuitIR.Netlist.Evaluate

/-!
# Evaluating and tracing embedded VHDL designs

`evaluate` applies a binary input vector to a combinational design. `trace` runs
a testbench and records physical times and delta cycles. Both accept the same
quoted or included VHDL source.

Use `#eval_vhdl dut "11"` to print the settled output vector of a quoted or
included design. For multiple entities, select the top with
`#eval_vhdl dut "11" (top := "adder")`. Lean programs can call `LeanVHDL.evaluate`
directly and handle errors as values.
-/

namespace LeanVHDL

open ResolvedCore VHDLFrontEnd

/-- Infer a top only if the design declares exactly one entity. -/
private def resolveTop (source : CST.Tree) (top : Option String) : Except String String := do
  if let some name := top then return name
  match source.find .entityDecl with
  | [] => throw "the design contains no entity declaration"
  | [entity] =>
    let some name := (View.identifiers entity).head? | throw "missing entity name"
    return name.spelling
  | _ => throw "multiple entities in the design, specify (top := \"name\")"

/-- Evaluate a binary input vector in flattened port order. An omitted top selects
the only declared entity. For many vectors, reuse a compiled `Netlist.Program`. -/
def evaluate (source : CST.Tree) (input : String) (top : Option String := none) :
    Except String String := do
  let entity ← resolveTop source top
  let checked ← CircuitIR.Netlist.compileSources [{name := entity, tree := source}] {entity}
  checked.program.evalBits input

/-- Simulate an embedded testbench until quiescence, interruption or a physical time limit.
`result.completion` distinguishes `std.env.stop` and `std.env.finish`. Both
return to Lean with the final trace and the optional VHDL integer status.
Omit the top for a single entity. For a clock, use
`trace source (limits := .untilTime (.of 100 .ns))` to include all updates
through 100 ns. Supply other quoted designs in dependency order with
`(imports := [device])`. The top entity is inferred from the final source.
Bind top-level types and values with `(genericMap := some "t => bit, n => 4")`.
Read one signal with `result.history "clk"` or inspect
`result.events` for all changes in simulation order. Reports and failed
assertions appear in `result.messages`. Use `result.hasErrors` to check
the run even when the configured severity threshold allowed it to continue. -/
def trace (source : CST.Tree) (top : Option String := none) (limits : Simulation.Limits := {})
    (imports : List CST.Tree := []) (genericMap : Option String := none) :
    Except String Simulation.Trace := do
  let entity ← resolveTop source top
  let dependencies : List SourceFile := imports.zipIdx.map fun (tree, i) =>
    {name := s!"import {i + 1}", tree}
  let files := dependencies ++ [{name := entity, tree := source}]
  (Simulation.runFiles files {entity} limits genericMap).mapError (SourceFile.formatDiagnostics files entity)

/--
`#eval_vhdl design "11"` evaluates a combinational VHDL design and prints its
settled output bits in the Lean Infoview. The design may come from a
`vhdl … where` block, a quotation or `#include_vhdl`.

Supply one `0` or `1` per input bit in flattened port order, or `""` for no
inputs. Outputs follow the same ordering convention. For example, a half
adder with sum before carry prints `01` for input `11`.

If the design declares several entities, select one explicitly with
`#eval_vhdl design "11" (top := "half_adder")`. Invalid vectors, ambiguous
tops and unsupported designs produce a Lean error. Use `LeanVHDL.evaluate`
to handle the result in a Lean program.
-/
syntax (name := evalVhdl) "#eval_vhdl " term:max term:max (" (" &"top" " := " str ")")? : command

macro_rules
  | `(#eval_vhdl $source:term $input:term $[(top := $top:str)]?) => do
    let selected ← match top with
      | some name => `(some $name)
      | none => `(none)
    `(#eval show IO Unit from do
        IO.println (← IO.ofExcept (LeanVHDL.evaluate $source $input $selected)))

end LeanVHDL
