/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.VHDLFrontEnd.Elab
import LeanVHDL.Simulation
import LeanVHDL.CircuitIR.Netlist.Schematic.Build

/-!
# Evaluating, synthesizing and tracing embedded VHDL designs

`evaluate` applies one input vector to a combinational design. `synthesize`
exports binary circuits and supported resolved IEEE buses as Verilog. `trace` runs a testbench
and records physical times and delta cycles. All accept quoted or included VHDL.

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

/-- Number imported sources in analysis order and name the last source after its top. -/
private def sourceFiles (entity : String) (source : CST.Tree) (imports : List CST.Tree) :
    List SourceFile :=
  let dependencies : List SourceFile := imports.zipIdx.map fun (tree, i) =>
    {name := s!"import {i + 1}", tree}
  dependencies ++ [{name := entity, tree := source}]

/-- Produce Verilog for binary or resolved IEEE RTL. Infer the top
from the final source or specify it explicitly. Supply dependencies in analysis
order and optional top-level generic associations in VHDL syntax. Use
`flatten` to inline selected instance paths in a hierarchical export. -/
def synthesize (source : CST.Tree) (top : Option String := none)
    (imports : List CST.Tree := []) (genericMap : Option String := none)
    (hierarchical := false) (optimize := false)
    (encoding := CircuitIR.Netlist.StateEncoding.binary) (flatten : List String := [])
    (dontTouch : List String := []) : Except String String := do
  let entity ← resolveTop source top
  CircuitIR.Netlist.synthesizeFiles (sourceFiles entity source imports) {entity} genericMap
    hierarchical optimize encoding flatten dontTouch

/-- Build both versions of the logical netlist for schematic inspection.
The default preserves module boundaries. Set `hierarchical := false` for
the scalar flat interface. Protected instances always keep their boundary. -/
def netlist (source : CST.Tree) (top : Option String := none)
    (imports : List CST.Tree := []) (genericMap : Option String := none)
    (hierarchical := true) (encoding := CircuitIR.Netlist.StateEncoding.binary)
    (flatten : List String := []) (dontTouch : List String := []) :
    Except String CircuitIR.Netlist.Schematic.Diagram := do
  let entity ← resolveTop source top
  CircuitIR.Netlist.Schematic.build (sourceFiles entity source imports) {entity} genericMap
    hierarchical encoding flatten dontTouch

/-- Evaluate a vector in flattened port order. Resolved circuits also take
one external drive per INOUT pin and return that pin's resolved level. -/
def evaluate (source : CST.Tree) (input : String) (top : Option String := none) :
    Except String String := do
  let entity ← resolveTop source top
  let circuit ← CircuitIR.Hardware.compile [{name := entity, tree := source}] {entity}
  circuit.eval input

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
  let files := sourceFiles entity source imports
  (Simulation.runFiles files {entity} limits genericMap).mapError (SourceFile.formatDiagnostics files entity)

/--
`#eval_vhdl design "11"` evaluates a combinational VHDL design and prints its
settled output bits in the Lean Infoview. The design may come from a
`vhdl … where` block, a quotation or `#include_vhdl`.

For a binary circuit, supply one `0` or `1` per input bit in flattened port
order, or `""` for no inputs. A resolved circuit accepts IEEE logic levels.
Each INOUT contributes an external input (`.` for absent) and a resolved
output. Outputs follow the same ordering convention. For example, a half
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

/-- Display the module in Lean or save it at an explicit destination. Rechecking
the same Lean document may repeat the command. An identical file is left intact. -/
def showVerilog (result : Except String String) (output : Option String) : IO Unit := do
  let text ← IO.ofExcept result
  let some path := output | IO.print text
  if ← System.FilePath.pathExists path then
    if (← IO.FS.readFile path) == text then return
    throw (IO.userError s!"refusing to overwrite '{path}'")
  IO.FS.withFile path .writeNew fun handle => do
    handle.putStr text
    handle.flush

declare_syntax_cat vhdlSynthOption
syntax "(" &"top" " := " str ")" : vhdlSynthOption
syntax "(" &"imports" " := " term ")" : vhdlSynthOption
syntax "(" &"genericMap" " := " str ")" : vhdlSynthOption
syntax "(" &"output" " := " str ")" : vhdlSynthOption
syntax "(" &"dontTouch" " := " term ")" : vhdlSynthOption
syntax "(" &"flatten" " := " term ")" : vhdlSynthOption
syntax "(" &"hierarchical" " := " term ")" : vhdlSynthOption
syntax "(" &"encoding" " := " term ")" : vhdlSynthOption
syntax "(" &"optimize" " := " term ")" : vhdlSynthOption

/-- `#synth_vhdl dut` shows Verilog in Infoview. Use `(output := "dut.v")`
to create a file instead. Existing files with different contents are preserved.

Select an entity with `(top := "adder")`, supply earlier designs with
`(imports := [cells])`, and set top generics with `(genericMap := "n => 4")`.
Use `(hierarchical := true)` to retain child modules and `(optimize := true)`
to simplify logic. Binary circuits also support pruning and gate sharing.
Resolved circuits preserve individual drivers and simplify their expressions
using IEEE logic. `(flatten := ["first.u", "second"])` inlines just those
boundaries and retains all other child modules.
`(dontTouch := ["u_delay"])` preserves one subtree and `(dontTouch := ["*"])`
protects the entire design. VHDL KEEP and DONT_TOUCH directives also apply.
For binary circuits, use `(encoding := .oneHot)` for one bit per state literal.
The default is `.binary`. `LeanVHDL.synthesize` returns the text directly. -/
syntax (name := synthVhdl) "#synth_vhdl " term:max (ppSpace vhdlSynthOption)* : command

macro_rules
  | `(#synth_vhdl $source:term $[$args:vhdlSynthOption]*) => do
    let mut top ← `(none)
    let mut imports ← `([])
    let mut genericMap ← `(none)
    let mut output ← `(none)
    let mut dontTouch ← `([])
    let mut flatten ← `([])
    let mut hierarchical ← `(false)
    let mut encoding ← `(LeanVHDL.CircuitIR.Netlist.StateEncoding.binary)
    let mut optimize ← `(false)
    let mut seen := []
    for arg in args do
      let key := arg.raw[1].getAtomVal
      if seen.contains key then Lean.Macro.throwErrorAt arg s!"duplicate option '{key}'"
      seen := key :: seen
      match arg with
      | `(vhdlSynthOption| (top := $name:str)) => top ← `(some $name)
      | `(vhdlSynthOption| (imports := $trees:term)) => imports := trees
      | `(vhdlSynthOption| (genericMap := $map:str)) => genericMap ← `(some $map)
      | `(vhdlSynthOption| (output := $path:str)) => output ← `(some $path)
      | `(vhdlSynthOption| (dontTouch := $paths:term)) => dontTouch := paths
      | `(vhdlSynthOption| (flatten := $paths:term)) => flatten := paths
      | `(vhdlSynthOption| (hierarchical := $flag:term)) => hierarchical := flag
      | `(vhdlSynthOption| (encoding := $mode:term)) => encoding := mode
      | `(vhdlSynthOption| (optimize := $flag:term)) => optimize := flag
      | _ => Lean.Macro.throwUnsupported
    `(#eval LeanVHDL.showVerilog
      (LeanVHDL.synthesize $source $top $imports $genericMap $hierarchical $optimize $encoding $flatten $dontTouch) $output)

end LeanVHDL
