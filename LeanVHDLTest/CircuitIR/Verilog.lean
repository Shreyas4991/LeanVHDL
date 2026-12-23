/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.Examples.LeanFiles.HalfAdder

/-!
# Structural Verilog export tests

These checks follow net identities across port associations, exercise the
two-state gate vocabulary and compare the emitted text with the Lean command.
They also distinguish designs that can be evaluated from designs that can
safely be exported without timing information or initialization assumptions.
-/

namespace LeanVHDLTest.Verilog

open LeanVHDL VHDLFrontEnd

/-- info:
module half_adder (
  input wire a,
  input wire b,
  output wire sum,
  output wire carry
);
  xor (sum, a, b);
  and (carry, a, b);
endmodule
-/
#guard_msgs in
#synth_vhdl Examples.HalfAdder.source

/-- A child used to exercise renamed and reordered ports. -/
def leaf := [vhdl|
  entity leaf is
    port (i : in bit; o : out bit);
  end entity;

  architecture rtl of leaf is
  begin
    o <= not i;
  end architecture;
|]

/-- Import the leaf and use a generic to select a path through the hierarchy. -/
def parent := [vhdl|
  entity parent is
    generic (n : positive := 1);
    port (a, b : in bit; q : out bit);
  end entity;

  architecture rtl of parent is
    signal x : bit;
  begin
    u : entity work.leaf port map (o => x, i => b);
    q <= x when n = 2 else a;
  end architecture;
|]

/-- Require exact output even when the module comes from several Lean declarations. -/
private def hierarchy : IO Unit := do
  let text ← IO.ofExcept (synthesize parent (imports := [leaf]) (genericMap := "n => 2"))
  unless text.contains "not (_net3, b);" && text.contains "assign q = 1'b1 ? _net3 : a;" do
    throw (IO.userError s!"incorrect hierarchical mux\n{text}")
  let files := [← IO.ofExcept (ResolvedCore.SourceFile.ofText "combined.vhdl"
    (leaf.source ++ "\n" ++ parent.source))]
  let combined ← IO.ofExcept (CircuitIR.Netlist.synthesizeFiles files {entity := "parent"} "n => 2")
  unless combined == text do throw (IO.userError "module text depends on file boundaries")

/-- A child input tied to a literal has an explicit source even though its
value is available at initialization. -/
private def tiedInput : IO Unit := do
  let design := [vhdl|
    entity tied is
      port (q : out bit);
    end entity;

    architecture rtl of tied is
    begin
      u : entity work.leaf port map ('1', q);
    end architecture;
  |]
  let text ← IO.ofExcept (synthesize design (imports := [leaf]))
  unless text.contains "assign _net1 = 1'b1;" && text.contains "not (q, _net1);" do
    throw (IO.userError s!"incorrect constant association\n{text}")

/-- Check the order of interleaved ports, keyword escaping, ordinal indices and
intermediate gate declarations. A scalar named b_0 must survive flattening. -/
private def identifiers : IO Unit := do
  let source := [vhdl|
    entity module is
      port (wire : in bit; b_0 : out bit; b : in bit_vector(5 downto 4); \q!\ : out bit);
    end entity;

    architecture rtl of module is
    begin
      b_0 <= not (wire and b(4));
      \q!\ <= b(5) xnor wire;
    end architecture;
  |]
  let text ← IO.ofExcept (synthesize source)
  let expected := "module _vhdl_module (
  input wire _vhdl_wire,
  output wire b_0,
  input wire b__0,
  input wire b__1,
  output wire _ext_92_113_33_92
);
  wire _tmp0;
  and (_tmp0, _vhdl_wire, b__1);
  not (b_0, _tmp0);
  xnor (_ext_92_113_33_92, b__0, _vhdl_wire);
endmodule
"
  unless text == expected do throw (IO.userError s!"unexpected flattened module\n{text}")

/-- Check primitive polarity and branching. Boolean equality is a one-bit XNOR. -/
private def gates : IO Unit := do
  let source := [vhdl|
    entity gates is
      port (a, b, sel : in boolean; y : out boolean_vector(0 to 8));
    end entity;

    architecture rtl of gates is
    begin
      y(0) <= a and b;
      y(1) <= a nand b;
      y(2) <= a or b;
      y(3) <= a nor b;
      y(4) <= a xor b;
      y(5) <= a xnor b;
      y(6) <= a = b;
      y(7) <= a /= b;
      y(8) <= true when sel else false;
    end architecture;
  |]
  let text ← IO.ofExcept (synthesize source)
  for (op, i) in ["and", "nand", "or", "nor", "xor", "xnor", "xnor", "xor"].zipIdx do
    unless text.contains s!"  {op} (y__{i}, a, b);" do
      throw (IO.userError s!"incorrect primitive for output {i}\n{text}")
  unless text.contains "assign y__8 = sel ? 1'b1 : 1'b0;" do
    throw (IO.userError s!"mux branches lost\n{text}")

/-- A delayed branch must fail even when the extractor can fold the mux. -/
private def rejections : IO Unit := do
  for (statement, reason) in [
      ("q <= a after 0 ns;", "AFTER"),
      ("q <= transport a;", "TRANSPORT"),
      ("q <= a when a = '0' else a after 1 ns;", "AFTER"),
      ("", "undriven net")] do
    let file ← IO.ofExcept (ResolvedCore.SourceFile.ofText "unsafe.vhdl" s!"entity unsafe is
  port (a : in bit; q : out bit);
end entity;

architecture rtl of unsafe is
begin
  {statement}
end architecture;")
    let checked ← IO.ofExcept (CircuitIR.Netlist.compileSources [file] {entity := "unsafe"})
    let .error _ := (CircuitIR.Netlist.Machine.mk checked []).toVerilog (optimize := true)
      | throw (IO.userError s!"optimization hid a timing constraint in '{statement}'")
    let .error errors := checked.toVerilog
      | throw (IO.userError s!"exported an unsafe design with '{statement}'")
    let message := ResolvedCore.SourceFile.formatDiagnostics [file] "unsafe" errors
    unless message.contains reason && message.contains "unsafe.vhdl:" do
      throw (IO.userError s!"missing source location or reason for '{statement}': {message}")

/-- Run as part of the native netlist suite without an external simulator. -/
def run : IO Unit := do
  hierarchy
  tiedInput
  identifiers
  gates
  rejections

end LeanVHDLTest.Verilog
