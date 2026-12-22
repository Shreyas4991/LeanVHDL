/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Arrays.GrayCode
import LeanVHDLTest.Simulation.Composite

/-!
# Aggregate construction, distribution and array bounds

The same process benches exercise LeanVHDL and the optional GHDL runner.
Distinct bounds and directions make an accidental reversal or a flattened
matrix with the wrong dimensions observable in the assertions.
-/

namespace LeanVHDLTest.AggregateTests

open Composite

/-- A matrix whose two index ranges can be chosen independently. -/
private def grid : String :=
  "type grid is array (integer range <>, integer range <>) of integer;
    variable m : grid(3 downto 2, 4 to 6) := ((1, 2, 3), (4, 5, 6));
    variable n : integer := 7;"

/-- A pair of independently addressable destinations. -/
private def pair : String :=
  "type pair is array (0 to 1) of integer;
    variable p : pair := (8, 9);
    variable i : integer := 0;"

/-- Signal targets must preserve the original waveform and evaluate each
right-hand side before scheduling transactions on the individual drivers. -/
private def delayed : Case := {
  label := "delayed-target"
  expected := .complete
  source := "entity bench is
end entity;

architecture sim of bench is
  signal a, b : bit;
begin
  (a, b) <= transport bit_vector'('1', '0') after 1 ns, bit_vector'('0', '1') after 3 ns;

  process
  begin
    wait for 2 ns;
    assert a = '1' and b = '0';
    wait for 2 ns;
    assert a = '0' and b = '1';
    report \"completed\";
    wait;
  end process;
end architecture;" }

/-- Reduced Billowitch tc1746. A concurrent assignment must have a
consistent guarded status across the complete destination list. -/
private def mixedGuard : Case := {
  label := "mixed-guard"
  expected := .reject "mixes guarded and unguarded signals"
  source := "entity bench is
end entity;

architecture sim of bench is
  function resolve(v : bit_vector) return bit is
  begin
    return '0';
  end function;

  signal a : resolve bit bus;
  signal b : bit;
begin
  (a, b) <= bit_vector'('0', '1');
end architecture;" }

/-- Shared positive cases, analysis rejections and runtime failures. -/
def cases : List Case := [
  {bench "ambiguous-concatenation"
    "type rows is array (1 to 2) of string(1 to 2);
    variable table_value : rows := (\"ab\", \"c\" & \"d\");"
    "" (.reject "either an element or a sequence") with expectedCode := some .ambiguous},
  bench "qualified-concatenation"
    "type rows is array (1 to 2) of string(1 to 2);
    variable table_value : rows := (\"ab\", string'(\"c\" & \"d\"));"
    "assert table_value(2) = \"cd\";",
  bench "matrix-order" grid
    "assert m(3, 5) = 2 and m(2, 4) = 4;
    m := (2 => (6 => n, others => 3), 3 => (n, others => 0));
    assert m(2, 6) = 7 and m(2, 5) = 3 and m(3, 4) = 7;
    m := (others => (others => n + 1));
    assert m(3, 6) = 8;",
  bench "named-rows" "type axis is (only);
    type grid is array (axis range <>, axis range <>) of bit;
    subtype cell is grid(only to only, only to only);
    function make_cell return cell is
    begin
      return (only => (only => '1'));
    end function;
    variable t : cell;"
    "t := make_cell;
    assert t(only, only) = '1';",
  bench "cube" "type cube is array (0 to 1, 3 downto 2, 0 to 1) of bit;
    variable c : cube := (others => (others => (others => '0')));"
    "c := ((('1','0'),('0','1')), (others => (others => '0')));
    assert c(0,2,1) = '1' and c(1,2,1) = '0';",
  bench "inferred" "type tile is array (natural range <>, natural range <>) of integer;
    constant t : tile := ((1, 2, 3), (4, 5, 6));
    constant last : integer := t(1, 2);"
    "assert t'length(1) = 2 and t'length(2) = 3 and last = 6;",
  bench "named-inference" "type tile is array (natural range <>, natural range <>) of integer;
    constant t : tile := (3 => (6 => 1, 7 => 2), 2 => (7 => 3, 6 => 4));"
    "assert t'left = 2 and t'right(2) = 7 and t(2,6) = 4;",
  bench "null-row" "type matrix is array (integer range <>, integer range <>) of integer;
    variable m : matrix(0 to 1, 6 to 3);
    variable n : integer := 0;"
    "m := (others => (others => 1 / n));
    assert m'length(2) = 0;",
  bench "string-rows" "type image is array (0 to 1, 3 downto 0) of bit;
    variable t : image := (\"0101\", X\"C\");"
    "assert t(0, 3) = '0' and t(1, 3) = '1';
    t := (others => \"0110\");
    assert t(1, 1) = '1';",
  bench "positional-parts" "variable v : bit_vector(3 downto 0) := \"1011\";"
    "v := (v(1 downto 0), v(3 downto 2));
    assert v = \"1110\";",
  bench "named-parts" "variable v : bit_vector(3 downto 0) := \"1011\";"
    "v := (3 downto 2 => v(1 downto 0), others => '0');
    assert v = \"1100\";",
  bench "dynamic-choice" "variable n : integer := 2;
    variable v : bit_vector(3 downto 0);"
    "v := (n to n+3 => '1');
    assert v = \"1111\";",
  bench "named-values" "variable v : bit_vector(5 downto 1);
    variable b : bit := '1';"
    "v := (5 | 1 => b, 3 downto 2 => not b, others => b);
    assert v = \"11001\";",
  bench "swap" pair
    "(p(1), p(0)) := p;
    assert p(0) = 9 and p(1) = 8;",
  bench "named-target" pair
    "(1 => p(0), 0 => p(1)) := p;
    assert p(0) = 9 and p(1) = 8;",
  bench "record-target" "type pair is record
      a, b : integer;
    end record;
    variable p : pair := (1, 2);"
    "(b => p.a, a => p.b) := p;
    assert p.a = 2 and p.b = 1;",
  bench "slice-target" "variable v : bit_vector(3 downto 0) := \"1011\";"
    "(v(1 downto 0), v(3 downto 2)) := v;
    assert v = \"1110\";",
  bench "conditional-target" pair
    "(p(1), p(0)) := p when i = 0 else pair'(1,2);
    assert p(0) = 9;",
  bench "selected-target" pair
    "with i select (p(0), p(1)) := pair'(4,5) when 0, p when others;
    assert p(1) = 5;",
  delayed,
  mixedGuard,
  bench "open-result" (grid ++ "
    function identity(a : grid) return grid is
    begin
      return a;
    end function;
    function total(a : grid) return integer is
      variable s : integer := 0;
    begin
      for j in a'reverse_range(2) loop
        for i in a'range(1) loop
          s := s + a(i,j);
        end loop;
      end loop;
      return s;
    end function;")
    "assert total(identity(m)) = 21;
    assert identity(m)(2,5) = 5;
    assert identity(m) = m;",
  bench "matrix-cast" (grid ++ "
    type image is array (integer range <>, integer range <>) of integer;
    function corner(a : image) return integer is
    begin
      return a(a'left(1), a'right(2));
    end function;")
    "assert corner(image(m)) = 3;
    assert grid(image(m)) = m;",
  bench "dynamic-slice" "variable a : bit_vector(6 downto 1) := \"101100\";
    variable i : integer := 5;
    function head(x : bit_vector) return bit is
    begin
      return x(x'left);
    end function;"
    "assert head(a(i downto i-1)) = '0';
    a(i downto i-2) := a(i+1 downto i-1);
    assert a = \"110100\";
    i := 3;
    assert head(a(i downto i-1)) = '1';",
  bench "dynamic-local" "variable x : bit_vector(5 downto 1) := \"10110\";
    function invert(a : bit_vector) return bit_vector is
      variable r : bit_vector(a'range);
    begin
      for i in a'range loop
        r(i) := not a(i);
      end loop;
      return r;
    end function;"
    "assert invert(x)(3) = '0';
    assert invert(x(4 downto 2)) = \"100\";",
  bench "slice-copyback" "variable x : bit_vector(6 downto 1) := \"000000\";
    variable i : integer := 5;
    procedure set_bits(variable a : inout bit_vector) is
    begin
      i := 3;
      wait for 1 ns;
      a(a'left) := '1';
      a(a'right) := '1';
    end procedure;"
    "set_bits(x(i downto i-2));
    assert x = \"010100\";",
  bench "alias-disjoint"
    "variable a : bit_vector(1 downto 0) := \"10\";
    alias v : bit_vector(0 to 1) is a;"
    "(a(1), v(1)) := bit_vector'(a(0), a(1));
    assert a = \"01\";",
  bench "alias-overlap"
    "variable a : bit_vector(1 downto 0);
    alias v : bit_vector(2 to 3) is a;"
    "(a(1), v(2)) := a;" (.reject "overlapping aggregate targets"),
  bench "duplicate-target" pair "(p(0), p(0)) := p;" (.reject "overlapping aggregate targets"),
  bench "dynamic-target" pair "(p(i), p(1)) := p;" (.reject "locally static name"),
  bench "others-target" pair "(p(0), others => p(1)) := p;" (.reject "others is not allowed"),
  bench "overlap" "variable v : bit_vector(3 downto 0);"
    "(v(3 downto 2), v(2 downto 1)) := v;" (.reject "overlapping aggregate targets"),
  bench "matrix-overlap" grid
    "m := (3 => (4 => 1, 4 => 2, others => 0), others => (others => 0));"
    (.reject "overlapping array aggregate choices"),
  bench "initial-shape" "type matrix is array (integer range <>, integer range <>) of bit;
    constant a : matrix(1 to 2, 1 to 3) := (\"101\", \"010\");
    constant b : matrix(1 to 3, 1 to 2) := a;"
    "null;" (.initialization "array dimensions"),
  bench "constant-result" "type matrix is array (integer range <>, integer range <>) of bit;
    function identity(a : matrix) return matrix is
    begin
      return a;
    end function;
    constant a : matrix(2 downto 1, 4 to 6) := (\"101\", \"010\");
    constant b : matrix := identity(a);"
    "assert b'left(1) = 2 and b'right(2) = 6 and b(1,5) = '1';",
  bench "returned-shape" (grid ++ "
    variable other : grid(0 to 2, 0 to 1);
    function identity(a : grid) return grid is
    begin
      return a;
    end function;")
    "other := identity(m);" (.bounds "array dimensions")]

/-- Run every bench with the native compiler and simulator. -/
def run : IO Unit := do
  cases.forM check
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.Arrays.GrayCode.source)
  for (name, times) in [("low_bit", [0, 5, 15]), ("high_bit", [0, 10, 20])] do
    let some changes := trace.history name | throw (IO.userError s!"missing {name}")
    unless !trace.hasErrors && changes.map (·.1.timeFs) == times.map (· * 1000000) &&
        changes.map Prod.snd == [.enumeration 0, .enumeration 1, .enumeration 0] do
      throw (IO.userError s!"unexpected {name} waveform {repr changes}")
  IO.println s!"Passed {cases.length} aggregate and shape cases and Gray code readback."

end LeanVHDLTest.AggregateTests
