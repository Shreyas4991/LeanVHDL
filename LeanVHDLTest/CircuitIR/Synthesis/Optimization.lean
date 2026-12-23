/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.CircuitIR.Synthesis.Fixture
import LeanVHDLTest.Examples.LeanFiles.DelayLine

/-!
# Logic optimization and structural preservation

These tests compare the exported structure as well as settled outputs.
A wire and a pair of inverters can have identical samples, so functional
tests alone cannot detect accidental removal of a delay line.
-/

namespace LeanVHDLTest.Synthesis

open LeanVHDL ResolvedCore CircuitIR.Netlist VHDLFrontEnd

/-- Exercise module, instance and signal constraints on a shared input. -/
def taps : Fixture := {
  name := "taps", inputs := 2, outputs := 3
  vectors := sweep 2, source := Examples.DelayLine.source }

/-- A redundant mux fed by two equivalent AND gates and a copy. Two
other AND gates are protected separately, including an unused assignment.
The same input pair also feeds two independent child instances. -/
def sharing : Fixture := {
  name := "sharing_demo", inputs := 3, outputs := 4
  vectors := sweep 3
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity product_bit is
      port (a, b : in std_logic; q : out std_logic);
    end entity;

    architecture rtl of product_bit is
    begin
      q <= a and b;
    end architecture;

    library ieee; use ieee.std_logic_1164.all;

    entity sharing_demo is
      port (x : in std_logic_vector(2 downto 0); y : out std_logic_vector(3 downto 0));
    end entity;

    architecture rtl of sharing_demo is
      signal first_gate, duplicate, passthrough, locked, witness : std_logic;
      attribute keep : boolean;
      attribute keep of locked : signal is true;
      attribute dont_touch : boolean;
      attribute dont_touch of spare : label is true;
    begin
      first_gate <= x(0) and x(1);
      duplicate <= x(1) and x(0);
      passthrough <= duplicate;
      y(0) <= first_gate when x(2) = '1' else passthrough;
      locked <= x(0) and x(1);
      spare : witness <= x(1) and x(0);
      y(1) <= locked xor x(2);
      left_unit : entity work.product_bit port map (x(0), x(1), y(2));
      right_unit : entity work.product_bit port map (x(0), x(1), y(3));
    end architecture;
  |] }

/-- The child supplies a constant for a product and mux. Swapped inputs
to an AND gate test commutative sharing across two output targets. -/
def simplifications : Fixture := {
  name := "simplify_demo", inputs := 2, outputs := 8
  vectors := sweep 2
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity tie_high is
      port (q : out std_logic);
    end entity;

    architecture rtl of tie_high is
    begin
      q <= '1';
    end architecture;

    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity simplify_demo is
      port (x : in std_logic_vector(1 downto 0); y : out std_logic_vector(7 downto 0));
    end entity;

    architecture rtl of simplify_demo is
      signal high_bit, low_bit, dead : std_logic;
      signal a, b : unsigned(1 downto 0);
    begin
      tie : entity work.tie_high port map (high_bit);
      low_bit <= not high_bit;
      dead <= x(0) or x(1);
      a <= high_bit & low_bit;
      b <= high_bit & high_bit;
      y(7 downto 4) <= std_logic_vector(a * b);
      y(3) <= x(0) and x(1);
      y(2) <= x(1) and x(0);
      y(1) <= x(0) or x(0);
      y(0) <= x(1) when high_bit = '1' else dead;
    end architecture;
  |] }

/-- Require the physical stages, the unused probe and the instance boundaries.
Only the unprotected redundant logic should disappear. -/
private def checkTaps (m : Machine) : IO Unit := do
  for hierarchy in [true,false] do
    let some text := (m.toVerilog hierarchy true).toOption
      | throw (IO.userError "protected export failed")
    unless (text.splitOn "not (").length == 5 && text.contains "buf (" &&
        text.contains "delay_line u_line" && text.contains " u_pair (" &&
        text.contains "dont_touch = \"true\"" && text.contains "xor (" &&
        !(text.contains " or (") do
      throw (IO.userError s!"lost protected stages or retained dead gates\n{text}")
  for path in ["u_line", "u_pair"] do
    let .error ds := m.toVerilog (flatten := [path])
      | throw (IO.userError s!"flattened protected instance {path}")
    unless ds.any (·.message.contains "protected") do
      throw (IO.userError s!"missing protection diagnostic for {path}")
  let some all := (m.toVerilog true true (dontTouch := ["*"])).toOption
    | throw (IO.userError "whole-design protection failed")
  unless all.contains " or (" && all.contains "pair_stage u_plain (" &&
      all.contains "pair_stage u_pair (" && !all.contains "assign q = d;" do
    throw (IO.userError s!"whole-design protection lost logic\n{all}")

/-- Check the folded product, pruned mux input and shared output gate. -/
private def checkReduction (m : Machine) : IO Unit := do
  let some stats := m.optimizationStats.toOption | throw (IO.userError "missing optimization report")
  unless stats.original > stats.retained && stats.folded ≥ 4 && stats.storage == 0 do
    throw (IO.userError s!"expected constant propagation and pruning, got {repr stats}")
  for hierarchy in [true,false] do
    let some text := (m.toVerilog hierarchy true).toOption
      | throw (IO.userError "optimized export failed")
    unless (text.splitOn "and (").length == 2 &&
        ![" or (", " ? ", " * ", "_word"].any (text.contains ·) do
      throw (IO.userError s!"missed simplification\n{text}")

/-- Both protected duplicates survive. Flattening makes the two children
eligible for reuse, while a retained child must drive its own result. -/
private def checkSharing (m : Machine) : IO Unit := do
  for hierarchy in [true,false] do
    let some stats := (m.optimizationStats hierarchy).toOption
      | throw (IO.userError "missing sharing report")
    let expected := if hierarchy then 1 else 3
    unless stats.shared == expected && stats.protectedGates == 2 &&
        stats.original == 9 && stats.retained == 7 do
      throw (IO.userError s!"incorrect sharing across module boundaries\n{repr stats}")
    let some text := (m.toVerilog hierarchy true).toOption
      | throw (IO.userError "shared gate export failed")
    unless (text.splitOn "*) and (").length == 3 && !text.contains " ? " &&
        (text.splitOn " and (").length == (if hierarchy then 5 else 4) do
      throw (IO.userError s!"expected two protected gates and no mux\n{text}")
  let some all := (m.optimizationStats true (dontTouch := ["*"])).toOption
    | throw (IO.userError "missing whole-design report")
  unless all.shared == 0 && all.original == all.retained && all.protectedGates == all.original do
    throw (IO.userError s!"modified a protected design\n{repr all}")

/-- Select structural assertions shared by the Lean and external suites. -/
def Fixture.checkOptimization (f : Fixture) (m : Machine) : IO Unit := do
  if f.name == sharing.name then checkSharing m
  if f.name == taps.name then checkTaps m
  if f.name == simplifications.name then checkReduction m

/-- Check protection without attributes, explicit architecture constraints
and invalid values on a design whose tapped path is otherwise unused. -/
def preservation : IO Unit := do
  let design := fun (attributes : String) => s!"entity chain is
  port (d : in bit; q : out bit);
end entity;

architecture rtl of chain is
  signal a, b : bit;
  {attributes}
begin
  a <= not d;
  b <= not a;
  q <= not (not d);
end architecture;"
  let exportDesign := fun attrs => do
    let file ← SourceFile.ofText "chain.vhdl" (design attrs)
    synthesizeFiles [file] {entity := "chain"} (optimize := true)
  let automatic ← IO.ofExcept (exportDesign "")
  unless (automatic.splitOn "not (").length == 3 do
    throw (IO.userError s!"adjacent inverter stages removed\n{automatic}")
  let attr := "attribute dont_touch : string; attribute dont_touch of rtl : architecture is "
  let whole ← IO.ofExcept (exportDesign (attr ++ "\"true\";"))
  unless (whole.splitOn "not (").length == 5 && whole.contains "keep_hierarchy" do
    throw (IO.userError s!"architecture attribute ignored\n{whole}")
  let .error reason := exportDesign (attr ++ "\"ture\";")
    | throw (IO.userError "malformed preservation directive silently ignored")
  unless reason.contains "preservation" do throw (IO.userError reason)

end LeanVHDLTest.Synthesis
