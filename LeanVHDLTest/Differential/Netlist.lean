/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Ghdl
import LeanVHDL.VHDLFrontEnd.Elab

/-!
# Comparing settled netlist outputs

Each design is paired with an independently specified port interface. A generated
VHDL testbench applies all binary input combinations and reports the outputs after
ten nanoseconds. The LeanVHDL command evaluates the same vectors in port order.
The comparison covers steady-state values and makes no timing claim.
-/

namespace LeanVHDLTest.Differential.Netlist

open System LeanVHDL.VHDLFrontEnd

/-- Signal types used by the comparison testbenches. -/
private inductive SignalType where
  | bit
  | logic
  | boolean
  | vector (width : Nat)

/-- VHDL spelling of a testbench signal type. -/
private def SignalType.vhdl : SignalType → String
  | .bit => "bit"
  | .logic => "std_logic"
  | .boolean => "boolean"
  | .vector n => s!"bit_vector({n - 1} downto 0)"

/-- Number of consecutive binary digits consumed by a port. -/
private def SignalType.width : SignalType → Nat
  | .vector n => n
  | _ => 1

/-- Translate one slice of an input vector to a VHDL literal of the required type. -/
private def SignalType.literal (kind : SignalType) (bits : String) : String :=
  match kind with
  | .boolean => if bits == "1" then "true" else "false"
  | .vector _ => s!"\"{bits}\""
  | _ => s!"'{bits}'"

/-- A DUT and the independent interface used to drive and observe it. -/
private structure Circuit where
  /-- Label for failure reports. -/
  name : String
  /-- Complete quoted design, with top entity T. -/
  tree : CST.Tree
  /-- Input names and types in flattened vector order. -/
  inputs : List (String × SignalType)
  /-- Output names and types in observation order. -/
  outputs : List (String × SignalType)

/-- Small combinational examples, including designs with no external inputs. -/
private def circuits : List Circuit := [
  ⟨"output_default_0_0", [vhdl|
    entity leaf is
      port (o : out bit := '0');
    end entity;

    architecture rtl of leaf is begin end;

    entity t is
      port (q : out bit);
    end entity;

    architecture rtl of t is
      signal x : bit := '0';
    begin
      u : entity work.leaf port map (o => x);
      q <= x;
    end;
  |], [], [("q", .bit)]⟩,
  ⟨"output_default_0_1", [vhdl|
    entity leaf is
      port (o : out bit := '0');
    end entity;

    architecture rtl of leaf is begin end;

    entity t is
      port (q : out bit);
    end entity;

    architecture rtl of t is
      signal x : bit := '1';
    begin
      u : entity work.leaf port map (o => x);
      q <= x;
    end;
  |], [], [("q", .bit)]⟩,
  ⟨"output_default_1_0", [vhdl|
    entity leaf is
      port (o : out bit := '1');
    end entity;

    architecture rtl of leaf is begin end;

    entity t is
      port (q : out bit);
    end entity;

    architecture rtl of t is
      signal x : bit := '0';
    begin
      u : entity work.leaf port map (o => x);
      q <= x;
    end;
  |], [], [("q", .bit)]⟩,
  ⟨"output_default_1_1", [vhdl|
    entity leaf is
      port (o : out bit := '1');
    end entity;

    architecture rtl of leaf is begin end;

    entity t is
      port (q : out bit);
    end entity;

    architecture rtl of t is
      signal x : bit := '1';
    begin
      u : entity work.leaf port map (o => x);
      q <= x;
    end;
  |], [], [("q", .bit)]⟩,
  ⟨"individual_output_defaults", [vhdl|
    entity leaf is
      port (o : out bit_vector(1 downto 0) := "10");
    end entity;

    architecture rtl of leaf is begin end;

    entity t is
      port (q, r : out bit);
    end entity;

    architecture rtl of t is
      signal x : bit := '0';
      signal y : bit := '1';
    begin
      u : entity work.leaf port map (o(0) => y, o(1) => x);
      q <= x;
      r <= y;
    end;
  |], [], [("q", .bit), ("r", .bit)]⟩,
  ⟨"and_not", [vhdl|
    entity t is
      port (a, b : in bit; q : out bit);
    end entity;

    architecture rtl of t is
      signal x : bit;
    begin
      x <= a and b;
      q <= not x;
    end;
  |], [("a", .bit), ("b", .bit)], [("q", .bit)]⟩,
  ⟨"ieee_operators", [vhdl|
    library ieee;
    use ieee.std_logic_1164.all;

    entity t is
      port (a, b : in std_logic; q : out std_logic);
    end entity;

    architecture rtl of t is begin
      q <= not ((a nand b) xor (a xnor (a nor b)));
    end;
  |], [("a", .logic), ("b", .logic)], [("q", .logic)]⟩,
  ⟨"mux", [vhdl|
    entity t is
      port (a, b : in bit; sel : in boolean; q : out bit);
    end entity;

    architecture rtl of t is begin
      process(all) begin
        if sel then q <= a; else q <= b; end if;
      end process;
    end;
  |], [("a", .bit), ("b", .bit), ("sel", .boolean)], [("q", .bit)]⟩,
  ⟨"named_hierarchy", [vhdl|
    entity unusual is
      port (A : in bit; Q : out bit);
    end entity;

    architecture impl of unusual is begin
      Q <= not A;
    end;

    entity t is
      port (a, b : in bit; q : out bit);
    end entity;

    architecture rtl of t is
      signal x : bit;
    begin
      u : entity work.unusual(impl) port map (Q => x, A => b);
      q <= x nand a;
    end;
  |], [("a", .bit), ("b", .bit)], [("q", .bit)]⟩,
  ⟨"array_positions", [vhdl|
    entity t is
      port (a : in bit_vector(1 downto 0); q : out bit_vector(1 downto 0));
    end entity;

    architecture rtl of t is begin
      q(0) <= not a(1);
      q(1) <= a(0);
    end;
  |], [("a", .vector 2)], [("q", .vector 2)]⟩,
  ⟨"generic_constant", [vhdl|
    entity t is
      generic (N : positive := 3);
      port (q : out boolean);
    end entity;

    architecture rtl of t is begin
      q <= (N=3);
    end;
  |], [], [("q", .boolean)]⟩,
  ⟨"constant_actual", [vhdl|
    entity leaf is
      port (a : in bit; q : out bit);
    end entity;

    architecture rtl of leaf is begin
      q <= a;
    end;

    entity t is
      port (q : out bit);
    end entity;

    architecture rtl of t is begin
      u : entity work.leaf(rtl) port map (a => '1', q => q);
    end;
  |], [], [("q", .bit)]⟩,
  ⟨"transport_annotation", [vhdl|
    entity t is
      port (a : in bit; q : out bit);
    end entity;

    architecture rtl of t is begin
      q <= transport not a after 2 ns;
    end;
  |], [("a", .bit)], [("q", .bit)]⟩,
  ⟨"expression_actual", [vhdl|
    entity leaf is
      port (A : in bit; Q : out bit);
    end entity;

    architecture rtl of leaf is begin
      Q <= not A;
    end;

    entity t is
      port (a, b : in bit; q : out bit);
    end entity;

    architecture rtl of t is begin
      u : entity work.leaf(rtl) port map (A => a and b, Q => q);
    end;
  |], [("a", .bit), ("b", .bit)], [("q", .bit)]⟩,
  ⟨"array_constant_actual", [vhdl|
    entity leaf is
      port (A : in bit_vector(1 downto 0); Q : out bit);
    end entity;

    architecture rtl of leaf is begin
      Q <= A(1) xor A(0);
    end;

    entity t is
      port (q : out bit);
    end entity;

    architecture rtl of t is begin
      u : entity work.leaf(rtl) port map (A => "10", Q => q);
    end;
  |], [], [("q", .bit)]⟩
]

/-- Enumerate binary input vectors, including one empty vector for a closed design. -/
private def vectors : Nat → List String
  | 0 => [""]
  | n + 1 => (vectors n).flatMap fun bits => [bits ++ "0", bits ++ "1"]

/-- Observe each output leaf in declaration order, including descending array indices. -/
private def observation (c : Circuit) : String :=
  String.intercalate " & " (c.outputs.flatMap fun (name, kind) =>
    match kind with
    | .vector n => (List.range n).reverse.map fun i => s!"digit({name}({i}))"
    | _ => [s!"digit({name})"])

/-- Drive each port from its slice of the input vector before taking a sample. -/
private def stimulus (c : Circuit) (bits : String) : String := Id.run do
  let mut remaining := bits.toSlice
  let mut text := ""
  for (name, kind) in c.inputs do
    let value := kind.literal (remaining.take kind.width).toString
    remaining := remaining.drop kind.width
    text := text ++ s!"{name}<={value};\n"
  return text ++ s!"wait for 10 ns; report \"RESULT:\" & {observation c};\n"

/-- Construct a self-terminating testbench. Reject nonbinary STD_LOGIC values
before converting them to characters for comparison. -/
private def testbench (c : Circuit) (inputs : List String) : String :=
  let signals := c.inputs ++ c.outputs
  let declarations := signals.map fun (name, kind) => s!"signal {name}:{kind.vhdl};"
  let ports := signals.map fun (name, _) => s!"{name}=>{name}"
  s!"library ieee; use ieee.std_logic_1164.all;

entity tb is
end entity;

architecture test of tb is
{String.intercalate "\n" declarations}
function digit(x:bit) return character is begin
  if x='1' then return '1';else return '0';end if;end;
function digit(x:std_logic) return character is begin
  assert x='0' or x='1' report \"non-Boolean output\" severity failure;
  if x='1' then return '1';else return '0';end if;end;
function digit(x:boolean) return character is begin
  if x then return '1';else return '0';end if;end;
begin
  u:entity work.t port map({String.intercalate "," ports});
  process begin
    {String.join (inputs.map (stimulus c))}
    std.env.finish;
    wait;
  end process;
end;"

/-- Run one circuit through both tools and require exactly one result per input. -/
private def check (exe : FilePath) (c : Circuit) : IO Nat :=
  withDesign c.name c.tree.source fun dir => do
    let inputs := vectors (c.inputs.map (fun p => p.2.width)).sum
    IO.FS.writeFile (dir / "tb.vhdl") (testbench c inputs)
    discard (checkedGhdl dir #["-a", "--std=08", "fixture.vhdl", "tb.vhdl"])
    discard (checkedGhdl dir #["-e", "--std=08", "tb"])
    let out ← checkedGhdl dir #["-r", "--std=08", "tb", "--assert-level=error"]
    let log := out.stdout ++ "\n" ++ out.stderr
    let results := (log.splitOn "\n").filterMap fun line =>
      match line.splitOn "RESULT:" with
      | [_, bits] => some bits.trimAscii.toString
      | _ => none
    unless results.length == inputs.length do
      throw (IO.userError s!"expected {inputs.length} samples, got {results.length}\n{log}")
    for bits in inputs, expected in results do
      let actual ← command exe.toString dir #["eval", "t", bits, "fixture.vhdl"] 60000
      unless actual.exitCode == 0 && actual.stdout.trimAscii.toString == expected do
        let detail := s!"GHDL {expected}, Lean {actual.stdout}{actual.stderr}"
        throw (IO.userError s!"input '{bits}': {detail}")
      Results.record "Netlist" s!"{c.name} {bits}" actual.stdout.trimAscii.toString expected
    return inputs.length

/-- Exercise the public CLI built alongside the test driver by Lake. -/
def run : IO Unit := do
  let exe := ((← IO.appPath).withFileName "leanvhdl").withExtension FilePath.exeExtension
  let mut count := 0
  for c in circuits do
    count := count + (← check exe c)
  IO.println s!"Netlist: {circuits.length} circuits, {count} settled output vectors passed."

end LeanVHDLTest.Differential.Netlist
