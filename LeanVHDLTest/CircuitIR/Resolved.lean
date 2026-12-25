/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.Examples.LeanFiles.SharedBus.Transceiver

/-!
# Shared signals, external pins and registered drive state

These tests exercise all combinations of three IEEE contributions, the
difference between absence and Z, and simultaneous storage updates. They
also construct invalid graphs independently of VHDL analysis.
-/

namespace LeanVHDLTest.ResolvedTests

open LeanVHDL ResolvedCore CircuitIR VHDLFrontEnd

/-- Two internal drivers and one external pin, with a separate readback. -/
def sharedPad := [vhdl|
  library ieee; use ieee.std_logic_1164.all;

  entity shared_pad is
    port (a, ea, b, eb : in std_logic; pad : inout std_logic; sense : out std_logic);
  end entity;

  architecture rtl of shared_pad is
  begin
    pad <= a when ea = '1' else 'Z';
    pad <= b when eb = '1' else 'Z';
    sense <= pad;
  end architecture;
|]

/-- An internal bus must retain two separate contributions even when
both are updated on the same rising edge. -/
def registered := [vhdl|
  library ieee; use ieee.std_logic_1164.all;

  entity registered_bus is
    port (clk, a, b : in std_logic; observed, prior : out std_logic);
  end entity;

  architecture rtl of registered_bus is
    signal line : std_logic := 'Z';
  begin
    process(clk)
    begin
      if rising_edge(clk) then
        line <= a;
        prior <= line;
      end if;
    end process;
    process(clk)
    begin
      if rising_edge(clk) then
        line <= b;
      end if;
    end process;
    observed <= line;
  end architecture;
|]

/-- A pair of independent clocked drivers exercises the distinction
between a child's local contribution and the value read back by both. -/
def pair : IO VHDLFrontEnd.CST.Tree := do
  let source := Examples.SharedBus.transceiver.source ++ "\n\n" ++ r#"library ieee; use ieee.std_logic_1164.all;

entity pair is
  port (
    clk, ea, eb : in std_logic;
    bus_level, qa, qb : out std_logic_vector(3 downto 0)
  );
end entity;

architecture rtl of pair is
  signal line : std_logic_vector(3 downto 0);
begin
  left_side : entity work.transceiver
    port map (
      clk => clk,
      enable => ea,
      payload => "1010",
      pins => line,
      sampled => qa
    );
  right_side : entity work.transceiver
    port map (
      clk => clk,
      enable => eb,
      payload => "1100",
      pins => line,
      sampled => qb
    );
  bus_level <= line;
end architecture;"#
  let file ← IO.ofExcept (ResolvedCore.SourceFile.ofText "pair.vhdl" source)
  return file.tree

/-- Rising and falling edges with each combination of output enables. -/
def pairInputs : List String :=
  ["010","110","010","011","111","011","001","101","001","000","100","000"]

/-- Compile a quoted design through the public extraction API. -/
def machine (name : String) (tree : CST.Tree) : IO Resolved.Machine :=
  IO.ofExcept (Resolved.compile [{name, tree}] {entity := name})

/-- The order also determines the iteration order of the GHDL comparison. -/
def triples : List String := Logic.all.flatMap fun a => Logic.all.flatMap fun b =>
  Logic.all.map fun c => String.ofList [a.toChar,'1',b.toChar,'1',c.toChar]

/-- A rising edge drives the bus and a falling edge samples its resolved value. -/
def clockInputs : List String :=
  ["011010ZZZZ","111010ZZZZ","0110101100","1000001100","0000001100","000000ZZZZ"]

private def expect (label : String) (actual expected : List String) : IO Unit := do
  unless actual == expected do throw (IO.userError s!"{label} returned {actual}, expected {expected}")

/-- Check schedule validation and a case that a fold initialized with Z
would get wrong if it ignored the IEEE singleton rule. -/
private def laws : IO Unit := do
  let d : Resolved.Driver 1 := {id := .process 0, data := .literal .dc}
  let graph : Resolved.Graph 1 := fun _ => .pad [d]
  let checked ← IO.ofExcept (Resolved.check graph)
  let env : Resolved.Environment 1 Logic := {input := fun _ => .u}
  let run := fun e => checked.settle Resolved.ieee e (fun _ _ => .u) 0
  unless run env == .dc && run {env with external := fun _ => some .z} == .x do
    throw (IO.userError "missing external source was confused with Z")
  for invalid in [Resolved.Equation.resolved [d,d], .single {d with data := .read 0}] do
    if let .ok _ := Resolved.check (fun _ => invalid) then
      throw (IO.userError "invalid resolved schedule accepted")

/-- Check all scalar combinations, contention, release and readback. -/
private def combinational : IO Unit := do
  let m ← machine "shared_pad" sharedPad
  for x in triples do
    let [a,_,b,_,c] := x.toList.filterMap Logic.ofChar? | throw (IO.userError "bad stimulus")
    let v := (Logic.resolve [a,b,c]).toChar
    let actual ← IO.ofExcept (m.eval x)
    unless actual == String.ofList [v,v] do throw (IO.userError s!"bad resolution for {x}")
  expect "tri-state" (← IO.ofExcept (m.run ["0000.","0111Z","0000H","1X00Z"]))
    ["ZZ","XX","HH","ZZ"]
  unless (← IO.ofExcept (evaluate sharedPad "0111Z")) == "XX" do
    throw (IO.userError "embedded evaluator lost contention")
  let output ← IO.ofExcept (synthesize sharedPad)
  unless output.contains "inout wire pad" && (output.splitOn "assign pad =").length == 3 do
    throw (IO.userError "Verilog lost one of the pad drivers")
  if let .ok _ := synthesize sharedPad (optimize := true) then
    throw (IO.userError "applied Boolean optimizations to resolved wires")

/-- Both child instances sample the resolved bus. Repeat the sequence to
exercise storage across long traces without rebuilding previous samples. -/
private def sharedHistory : IO Unit := do
  let m ← machine "pair" (← pair)
  let first := ["ZZZZUUUUUUUU","1010UUUUUUUU","101010101010","101010101010",
    "1XX010101010","1XX01XX01XX0","1XX01XX01XX0","11001XX01XX0","110011001100",
    "110011001100","ZZZZ11001100","ZZZZZZZZZZZZ"]
  let later := ["ZZZZZZZZZZZZ","1010ZZZZZZZZ"] ++ first.drop 2
  let inputs := (List.replicate 64 pairInputs).flatten
  expect "two transceivers" (← IO.ofExcept (m.run inputs))
    (first ++ (List.replicate 63 later).flatten)

/-- Validate the execution model, its front end and the export boundary. -/
def run : IO Unit := do
  laws
  combinational
  sharedHistory
  let m ← machine "transceiver" Examples.SharedBus.transceiver
  expect "transceiver" (← IO.ofExcept (m.run clockInputs))
    ["ZZZZUUUU","1010UUUU","1XX01XX0","11001XX0","11001100","ZZZZ1100"]
  let r ← machine "registered_bus" registered
  expect "two registers" (← IO.ofExcept (r.run ["001","101","011","111","000","100"]))
    ["ZU","XZ","XZ","1X","1X","01"]
  let text ← IO.ofExcept m.toVerilog
  unless text.contains "_oe ?" && text.contains "negedge clk" do
    throw (IO.userError "missing output enable or sampling edge")
  IO.println "Resolved circuit tests passed for 729 IEEE triples, pad readback and simultaneous edges."

end LeanVHDLTest.ResolvedTests
