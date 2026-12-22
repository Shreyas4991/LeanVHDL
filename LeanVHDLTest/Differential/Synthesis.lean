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

/-- Drive the flattened interface positionally to check the order of every leaf. -/
private def testbench (f : LeanVHDLTest.Synthesis.Fixture) : String :=
  let pins := fun (name : String) (width : Nat) =>
    (List.range width).reverse.map fun i => s!"{name}[{i}]"
  let ports := String.intercalate ", " (pins "x" f.inputs ++ pins "y" f.outputs)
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

/-- Compile and execute the exact exported bytes. Intentional latch inference
is confined to the transparent-latch test. -/
private def compareVerilog (f : LeanVHDLTest.Synthesis.Fixture) (dir exe : FilePath)
    (expected : List String) (optimized : Bool) : IO Unit := do
  let opts := if optimized then #["--hierarchical", "--optimize"] else #[]
  let emitted ← runTool dir exe.toString (#["synth", f.name, "fixture.vhdl"] ++ opts)
  let embedded := LeanVHDL.synthesize f.source f.name (hierarchical := optimized) (optimize := optimized)
  unless emitted == (← IO.ofExcept embedded) do
    throw (IO.userError "the CLI and Lean emitted different modules")
  IO.FS.writeFile (dir / "design.v") emitted
  IO.FS.writeFile (dir / "bench.sv") (testbench f)
  let flags := if f.name == "latches" then #["-Wno-LATCH"] else #[]
  discard (runTool dir "verilator" (#["--binary", "--timing", "-j", "2", "--top-module",
    "bench", "bench.sv", "design.v"] ++ flags))
  let log ← runTool dir (dir / "obj_dir" / "Vbench").toString #[]
  let mode := if optimized then "optimized hierarchy" else "flat"
  f.compare s!"Verilator ({mode})" expected (samples log)

/-- Run each reference tool in an isolated work directory and fail at the
first divergent sample. Neither external simulator is a library dependency. -/
def run : IO Unit := do
  let exe := ((← IO.appPath).withFileName "leanvhdl").withExtension FilePath.exeExtension
  IO.println (← runTool (← IO.currentDir) "verilator" #["--version"]).trimAscii
  for f in fixtures do
    withDesign f.name f.source.source fun dir => do
      let expected ← f.check
      IO.FS.writeFile (dir / "bench.vhdl") f.bench
      discard (checkedGhdl dir #["-a", "--std=08", "fixture.vhdl", "bench.vhdl"])
      let g ← checkedGhdl dir #["--elab-run", "--std=08", "bench", "--assert-level=error"]
      f.compare "GHDL" expected (samples (g.stdout ++ "\n" ++ g.stderr))
      compareVerilog f dir exe expected false
      withDesign f.name f.source.source fun fresh => compareVerilog f fresh exe expected true
      IO.println s!"{f.name}: {expected.length} samples matched in both Verilog modes, CircuitIR, LeanVHDL and GHDL"

end LeanVHDLTest.Differential.Synthesis
