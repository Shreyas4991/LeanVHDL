/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.CircuitIR.Synthesis
import LeanVHDLTest.Differential.Ghdl

/-!
# Cross-checking emitted Verilog against VHDL

The optional synthesis suite compares four executions of each fixture.
LeanVHDL and GHDL simulate its VHDL. CircuitIR steps the extracted state
machine and Verilator runs the exported module. The CLI must emit exactly
the bytes produced by the embedded Lean API before Verilator sees them.
-/

namespace LeanVHDLTest.Differential.Synthesis

open System LeanVHDLTest.Synthesis

/-- Only marked samples belong to the comparison. Report counts are checked
independently so a failed run cannot pass with an empty transcript. -/
private def samples (log : String) : List String :=
  (log.splitOn "\n").filterMap fun line =>
    match line.splitOn "sample " with
    | [_, bits] => some bits.trimAscii.toString
    | _ => none

/-- Check the flat leaf order positionally and the packed interface by name. -/
private def testbench (f : LeanVHDLTest.Synthesis.Fixture) (hierarchical : Bool) : String :=
  let pins := fun (name : String) (width : Nat) =>
    (List.range width).reverse.map fun i => s!"{name}[{i}]"
  let ports := if hierarchical then ".x(x), .y(y)" else
    String.intercalate ", " (pins "x" f.inputs ++ pins "y" f.outputs)
  let steps := f.vectors.map fun x =>
    s!"    x = {f.inputs}'b{x}; #1; $display(\"sample %b\", y);"
  s!"module bench;
  reg [{f.inputs - 1}:0] x;
  wire [{f.outputs - 1}:0] y;
  {f.name} u ({ports});
  initial begin
{String.intercalate "\n" steps}
    $finish;
  end
endmodule
"

/-- Preserve tool output on compilation, timeout or execution failure. -/
private def runTool (dir : FilePath) (exe : String) (args : Array String) : IO String := do
  let result ← command exe dir args 120000
  unless result.exitCode == 0 do
    throw (IO.userError s!"{exe} exited with {result.exitCode}\n{result.stdout}{result.stderr}")
  return result.stdout

/-- An export configuration shared by the embedded and file-based entry points. -/
private structure Mode where
  /-- Description used in mismatch diagnostics. -/
  name : String
  /-- Keep hierarchical, packed ports. -/
  hierarchy : Bool := false
  /-- Enable global optimization and expression sharing. -/
  optimize : Bool := false
  /-- Instance boundaries to inline. -/
  flatten : List String := []
  /-- Instance subtrees to retain unchanged. -/
  dontTouch : List String := []

/-- Compare both default modes and any additional structural cases. -/
private def modes (f : LeanVHDLTest.Synthesis.Fixture) : List Mode := Id.run do
  let mut result : List Mode := [{name := "flat"},
    {name := "optimized hierarchy", hierarchy := true, optimize := true}]
  if !f.inlinePaths.isEmpty then
    result := {name := "selective", flatten := f.inlinePaths} :: result
  if [sharing.name, taps.name, simplifications.name].contains f.name then
    result := {name := "optimized scalar ports", optimize := true} :: result
  if [sharing.name, taps.name].contains f.name then
    result := {name := "protected design", optimize := true, dontTouch := ["*"]} :: result
  return result

/-- Compile and execute the exact exported bytes. Allow inferred latches only
on the two explicit latch fixtures. -/
private def compareVerilog (f : LeanVHDLTest.Synthesis.Fixture) (dir exe : FilePath)
    (expected : List String) (mode : Mode) : IO Unit := do
  let opts := if mode.hierarchy then #["--hierarchical"] else #[]
  let opts := if mode.optimize then opts.push "--optimize" else opts
  let opts := opts ++ (mode.flatten.flatMap fun path => ["--flatten", path]).toArray
  let opts := opts ++ (mode.dontTouch.flatMap fun path => ["--dont-touch", path]).toArray
  let hot := ["controller","sequencer"].contains f.name && mode.optimize
  let opts := if hot then opts.push "--one-hot" else opts
  let emitted ← runTool dir exe.toString (#["synth", f.name, "fixture.vhdl"] ++ opts)
  let embedded := LeanVHDL.synthesize f.source f.name
    (hierarchical := mode.hierarchy) (optimize := mode.optimize)
    (encoding := if hot then .oneHot else .binary) (flatten := mode.flatten) (dontTouch := mode.dontTouch)
  unless emitted == (← IO.ofExcept embedded) do
    throw (IO.userError "the CLI and Lean emitted different modules")
  IO.FS.writeFile (dir / "design.v") emitted
  IO.FS.writeFile (dir / "bench.sv") (testbench f (mode.hierarchy || !mode.flatten.isEmpty))
  let flags := match f.name with
    | "register_pair" => #["-Wno-ASCRANGE"] -- Its payload uses the VHDL range 4 to 5.
    | "latches" => #["-Wno-LATCH"]
    | "phases" => #["-Wno-LATCH", "-Wno-UNOPTFLAT"]
    | _ => #[]
  discard (runTool dir "verilator" (#["--binary", "--timing", "-j", "2", "--top-module",
    "bench", "bench.sv", "design.v"] ++ flags))
  let log ← runTool dir (dir / "obj_dir" / "Vbench").toString #[]
  f.compare s!"Verilator ({mode.name})" expected (samples log)

/-- Recognize only the internal failure observed when GHDL 6 analyzes
the attribute on a concurrent assignment label in the sharing fixture. -/
private def assignmentCrash (f : LeanVHDLTest.Synthesis.Fixture) (out : IO.Process.Output) : Bool :=
  let log := out.stdout ++ out.stderr
  f.name == sharing.name && out.exitCode == 1 && log.contains "GHDL Bug occurred" &&
    log.contains "get_entity_class_kind: cannot handle IIR_KIND_CONCURRENT_SIMPLE_SIGNAL_ASSIGNMENT" &&
    log.contains "TYPES.INTERNAL_ERROR"

/-- Run the original design first. A known analysis crash has no samples.
Unexpected compiler failures and all simulation errors still fail the test. -/
private def simulate (f : LeanVHDLTest.Synthesis.Fixture) (dir : FilePath) :
    IO (Option (List String)) := do
  IO.FS.writeFile (dir / "bench.vhdl") f.bench
  let out ← ghdl dir #["-a", "--std=08", "fixture.vhdl", "bench.vhdl"] 60000
  if assignmentCrash f out then return none
  unless out.exitCode == 0 do throw (IO.userError (describe out))
  let g ← checkedGhdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
  return some (samples (g.stdout ++ "\n" ++ g.stderr))

/-- The label attribute is never read by the testbench or the design.
Remove just its specification for a separate behavioral control. -/
private def assignmentControl (f : LeanVHDLTest.Synthesis.Fixture) (expected : List String) :
    IO String := do
  let [before,after] := f.source.source.splitOn "attribute dont_touch of spare : label is true;"
    | throw (IO.userError "missing unique assignment attribute")
  withDesign "assignment control" (before ++ after) fun fresh => do
    let some actual ← simulate f fresh | throw (IO.userError "GHDL crashed on assignment control")
    f.compare "GHDL assignment control" expected actual
  return s!"GHDL crashed on assignment label, {expected.length}/{expected.length} control samples matched"

/-- GHDL 6.0.0 LLVM can discard the converted output of an INOUT array.
Check both full transcripts and require the explicit conversions to agree.
A fixed reference compiler goes through the normal comparison path. -/
private def reference (f : LeanVHDLTest.Synthesis.Fixture) (dir : FilePath)
    (expected : List String) : IO String := do
  let some actual ← simulate f dir | return ← assignmentControl f expected
  if f.name == "formals" && actual != expected then
    f.compare "conversion oracle" ["10","00","01","11"] expected
    f.compare "known GHDL copyback discrepancy" ["00","10","01","11"] actual
    let original := f.source.source
    let expanded := original.replace "edit(complement(v) => complement(t));"
      "t := complement(t); edit(t); t := complement(t);"
    if expanded == original then throw (IO.userError "missing converted call in formals")
    withDesign "explicit copyback" expanded fun fresh => do
      let some control ← simulate f fresh | throw (IO.userError "missing conversion control")
      f.compare "GHDL explicit conversion" expected control
    IO.println "formals: 2 GHDL copyback differences, all 4 explicit conversions matched"
    return "2/4 matched GHDL"
  f.compare "GHDL" expected actual
  return s!"{expected.length}/{expected.length} matched GHDL"

/-- Run each reference tool in an isolated work directory and fail at the
first divergent sample. Neither external simulator is a library dependency. -/
def run (pattern : String := "") : IO Unit := do
  let selected := fixtures.filter fun f => f.name.contains pattern
  if selected.isEmpty then throw (IO.userError s!"no synthesis fixture matching '{pattern}'")
  let exe := ((← IO.appPath).withFileName "leanvhdl").withExtension FilePath.exeExtension
  IO.println (← runTool (← IO.currentDir) "verilator" #["--version"]).trimAscii
  for f in selected do
    withDesign f.name f.source.source fun dir => do
      let expected ← f.check
      let observation ← reference f dir expected
      let configs := modes f
      for mode in configs do
        withDesign f.name f.source.source fun fresh => compareVerilog f fresh exe expected mode
      IO.println s!"{f.name}: {expected.length} samples matched {configs.length} Verilog modes, CircuitIR and LeanVHDL, {observation}"
      (← IO.getStdout).flush

end LeanVHDLTest.Differential.Synthesis
