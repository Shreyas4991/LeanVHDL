/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.CircuitIR.Resolved
import LeanVHDLTest.CircuitIR.Synthesis
import LeanVHDLTest.Differential.Ghdl

/-!
# Comparing resolved circuits with external simulators

GHDL checks all nine levels on a shared wire, converted pins and two
transceivers with contention and release. Verilator executes the flat and
hierarchical modules with one active owner at a time. Only binary observations
enter the latter comparison.
-/

namespace LeanVHDLTest.Differential.ResolvedRTL

open LeanVHDL LeanVHDLTest.ResolvedTests System

/-- Apply three independent contributions in IEEE enumeration order. -/
private def padBench := "library ieee; use ieee.std_logic_1164.all;

entity bench is
end entity;

architecture rtl of bench is
  signal a, b, pad, sense : std_logic;
begin
  dut : entity work.shared_pad
    port map (
      a => a,
      ea => '1',
      b => b,
      eb => '1',
      pad => pad,
      sense => sense
    );
  process
  begin
    for i in std_ulogic loop
      for j in std_ulogic loop
        for k in std_ulogic loop
          a <= i;
          b <= j;
          pad <= k;
          wait for 1 ns;
          report \"sample \" & to_string(pad) & to_string(sense);
        end loop;
      end loop;
    end loop;
    wait;
  end process;
end architecture;"

/-- Allow the external assignment to reach the bus before the clock edge.
A sample in CircuitIR assumes the data and external drives are stable. -/
private def clockBench (entity : String) (initialized := false) : String :=
  let init := if initialized then " := \"ZZZZ\"" else ""
  let steps := clockInputs.map fun x =>
    s!"    stimulus <= \"{x}\"; wait for 1 ns; clk <= stimulus(9); wait for 1 ns;\n" ++
      "    report \"sample \" & to_string(pins) & to_string(q);"
  s!"library ieee; use ieee.std_logic_1164.all;

entity bench is
end entity;

architecture rtl of bench is
  signal stimulus : std_logic_vector(9 downto 0) := \"{clockInputs.head!}\";
  signal clk : std_logic := '0';
  signal pins : std_logic_vector(3 downto 0){init};
  signal q : std_logic_vector(3 downto 0);
begin
  pins <= stimulus(3 downto 0);
  dut : entity work.{entity}
    port map (
      clk => clk,
      enable => stimulus(8),
      payload => stimulus(7 downto 4),
      pins => pins,
      sampled => q
    );
  process
  begin
{String.intercalate "\n" steps}
    wait;
  end process;
end architecture;"

/-- Require all samples and preserve diagnostics for mismatches. -/
private def compare (name : String) (expected : List String) (log : String)
    (checkInitialDrive := false) : IO Unit := do
  let actual := samples log
  unless actual.length == expected.length do
    throw (IO.userError s!"{name}: expected {expected.length} samples, got {actual.length}")
  let mut matched := 0
  for x in expected, y in actual, k in [:expected.length] do
    -- GHDL 6.0.0 reuses the initial readback as the outward drive.
    -- Accept only this pair at this index. A corrected GHDL passes normally.
    if checkInitialDrive && k == 0 && x == "ZZZZUUUU" && y == "UUUUUUUU" then
      IO.println s!"{name}: documented initialization difference at 0, Lean {x}, GHDL {y}"
      continue
    unless x == y do throw (IO.userError s!"{name} sample {k}: expected {x}, got {y}")
    matched := matched + 1
  IO.println s!"{name}: {matched}/{actual.length} samples matched"

/-- Run the original design and compare against extracted equations. -/
private def reference (name : String) (tree : VHDLFrontEnd.CST.Tree)
    (bench : String) (inputs : List String) (checkInitialDrive := false) : IO Unit := do
  let m ← machine name tree
  let expected ← IO.ofExcept (m.run inputs)
  withDesign name tree.source fun dir => do
    IO.FS.writeFile (dir / "bench.vhdl") bench
    discard (checkedGhdl dir #["-a","--std=08","fixture.vhdl","bench.vhdl"])
    let result ← checkedGhdl dir #["--elab-run","--std=08","bench","--assert-level=error"]
    let label := if checkInitialDrive then name ++ " (initial U)" else name
    compare s!"GHDL {label}" expected (result.stdout ++ result.stderr) checkInitialDrive

/-- Compare the shared line and both sampled outputs after each edge. -/
private def pairBench := r#"library ieee; use ieee.std_logic_1164.all;

entity bench is
end entity;

architecture sim of bench is
  signal x : std_logic_vector(2 downto 0) := "010";
  signal line, qa, qb : std_logic_vector(3 downto 0);
begin
  dut : entity work.pair
    port map (
      clk => x(2),
      ea => x(1),
      eb => x(0),
      bus_level => line,
      qa => qa,
      qb => qb
    );
  process
    procedure step(v : std_logic_vector) is
    begin
      x <= v;
      wait for 1 ns;
      report "sample " & to_string(line) & to_string(qa) & to_string(qb);
    end procedure;
  begin
    step("010"); step("110"); step("010");
    step("011"); step("111"); step("011");
    step("001"); step("101"); step("001");
    step("000"); step("100"); step("000");
    wait;
  end process;
end architecture;"#

/-- Keep setup and hold separate from clock edges. The internal driver
releases before the external driver takes control. -/
private def benchSV (convertedPort := false) : String :=
  let dut := if convertedPort then "converted_pad dut(clk, enable, 4'b1010, pins, sampled);"
    else "transceiver dut(clk, enable, 1'b1, 1'b0, 1'b1, 1'b0,\n" ++
      "    pins[3], pins[2], pins[1], pins[0], sampled[3], sampled[2], sampled[1], sampled[0]);"
  s!"module bench;
  reg clk = 0, enable = 1, ext = 0;
  wire [3:0] pins, sampled;
  assign pins = ext ? 4'b1100 : 4'bzzzz;
  {dut}
  initial begin
    #1; clk = 1; #1; clk = 0; #1;
    $display(\"sample %b%b\",pins,sampled);
    enable = 0; #1; clk = 1; #1; ext = 1; #1;
    $display(\"sample %b%b\",pins,sampled);
    clk = 0; #1; $display(\"sample %b%b\",pins,sampled);
    $finish;
  end
endmodule"

/-- Transfer ownership of the bus without an undriven observation. -/
private def handoff (hierarchical : Bool) : String :=
  let pins := if hierarchical then "level, qa, qb" else
    String.intercalate ", " (["level","qa","qb"].flatMap fun name =>
      [3,2,1,0].map fun i => s!"{name}[{i}]")
  s!"module bench;
  reg clk = 0, ea = 1, eb = 0;
  wire [3:0] level, qa, qb;
  pair dut(clk, ea, eb, {pins});
  initial begin
    #1; clk = 1; #1; clk = 0; #1;
    $display(\"sample %b%b%b\",level,qa,qb);
    ea = 0; eb = 1; #1; clk = 1; #1;
    $display(\"sample %b%b%b\",level,qa,qb);
    clk = 0; #1; $display(\"sample %b%b%b\",level,qa,qb);
    $finish;
  end
endmodule"

/-- Execute a synthesized module and require every binary sample. -/
private def execute (name text bench : String) (expected : List String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "dut.v") text
    IO.FS.writeFile (dir / "bench.sv") bench
    let built ← command "verilator" dir #["--binary","--timing","-j","1",
      "--top-module","bench","bench.sv","dut.v"] 120000
    unless built.exitCode == 0 do throw (IO.userError (built.stdout ++ built.stderr))
    let out ← command (dir / "obj_dir" / "Vbench").toString dir #[] 10000
    unless out.exitCode == 0 do throw (IO.userError (out.stdout ++ out.stderr))
    compare s!"Verilator {name}" expected out.stdout

/-- Check the single device, the two owners, and converted pad directions. -/
private def verilog : IO Unit := do
  let text ← IO.ofExcept (synthesize Examples.SharedBus.transceiver)
  execute "transceiver" text (benchSV false) ["10101010","11001010","11001100"]
  let tree ← pair
  for hierarchy in [false,true] do
    let rtl ← IO.ofExcept (synthesize tree (some "pair") (hierarchical := hierarchy)
      (optimize := hierarchy))
    let label := if hierarchy then "hierarchical optimized" else "flat"
    execute ("pair " ++ label) rtl (handoff hierarchy) ["101010101010","110010101010","110011001100"]
  let rtl ← IO.ofExcept (synthesize (← converted) (some "converted_pad")
    (hierarchical := true) (optimize := true))
  execute "converted_pad" rtl (benchSV true) ["01011010","11001010","11000011"]

/-- One VHDL testbench and the corresponding input order for CircuitIR. -/
structure Bench where
  /-- Entity to extract from the design. -/
  name : String
  /-- Source shared by the simulators and the extractor. -/
  tree : VHDLFrontEnd.CST.Tree
  /-- VHDL observing the outputs after each stimulus. -/
  source : String
  /-- Input vectors in simulation order. -/
  inputs : List String
  /-- Only the uninitialized converted pad has a known startup discrepancy. -/
  checkInitialDrive : Bool := false

/-- Sweep the nine levels and compare the uninitialized pad with a released control. -/
def benches : IO (List Bench) := do
  let levels := ResolvedCore.Logic.all
  let vectors := levels.flatMap fun a => levels.map fun b => String.ofList [a.toChar,b.toChar]
  let nested := { (← Synthesis.competingBus) with vectors }
  let device ← converted
  return [
    ⟨"shared_pad", sharedPad, padBench, triples, false⟩,
    ⟨"transceiver", Examples.SharedBus.transceiver, clockBench "transceiver", clockInputs, false⟩,
    ⟨"converted_pad", device, clockBench "converted_pad", clockInputs, true⟩,
    ⟨"converted_pad", device, clockBench "converted_pad" true, clockInputs, false⟩,
    ⟨"pair", ← pair, pairBench, pairInputs, false⟩,
    ⟨nested.name, nested.source, nested.bench, vectors, false⟩]

/-- Check the full resolution domain and the binary hardware projection. -/
def run : IO Unit := do
  for b in ← benches do
    reference b.name b.tree b.source b.inputs b.checkInitialDrive
  verilog

end LeanVHDLTest.Differential.ResolvedRTL
