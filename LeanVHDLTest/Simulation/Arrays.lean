/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Arrays.Scratchpad

/-!
# Local array simulation tests

The benches exercise indexed reads, variable updates, slices and procedure
copy-back. Each successful run must reach its final report. Negative cases
must pass elaboration and produce a specific runtime bounds diagnostic.
The optional GHDL suite runs the same designs without promoting warnings.
-/

namespace LeanVHDLTest.ArrayTests

open LeanVHDL LeanVHDL.ResolvedCore

/-- A self-checking process and its expected simulation outcome. -/
structure Case where
  /-- Name printed when a fixture fails. -/
  label : String
  /-- Shared source for both compilers. -/
  source : String
  /-- Required native runtime error, absent for successful simulations. -/
  failure : Option String := none

/-- Enclose one process in an independent design with an explicit success report. -/
private def bench (label declarations statements : String) (failure : Option String := none) : Case :=
  {label, failure, source := s!"entity bench is
end entity;

architecture sim of bench is
begin
  process
    {declarations}
  begin
    {statements}
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- A descending word inside an ascending array with a negative lower bound. -/
private def nestedDecls : String :=
  "type word is array (5 downto 3) of bit;
    type memory is array (integer range <>) of word;
    variable rows : memory(-2 to 1);
    variable i : integer := -1;
    variable j : integer := 4;"

/-- Two matrices of the same shape with opposite index directions. -/
private def matrixDecls : String :=
  "type grid is array (integer range <>, integer range <>) of bit;
    variable a : grid(3 downto 2, -1 to 1);
    variable b : grid(1 to 2, 6 downto 4);
    variable r : integer := 3;
    variable c : integer := 0;"

/-- A nonuniform initial word exposes destructive overlap during slice copying. -/
private def slicesDecls : String :=
  "type word is array (integer range <>) of bit;
    variable a : word(3 to 7) := \"10110\";"

/-- Both objects contain six bits, split into different numbers of rows. -/
private def shapeMismatchDecls : String :=
  "type grid is array (integer range <>, integer range <>) of bit;
    variable a : grid(1 to 2, 1 to 3);
    variable b : grid(1 to 3, 1 to 2);"

/-- Index 1 is in range on the root object and outside the slice 2 to 3. -/
private def sliceIndexTargetDecls : String :=
  "type word is array (integer range <>) of bit;
    variable a : word(1 to 3);
    variable i : integer := 1;"

/-- Simulation cases shared by the native and optional comparison suites. -/
def cases : List Case := [
  -- Keep the known GHDL translation failure separate from the dynamic control.
  bench "null-concatenation"
    "variable a : bit_vector(6 downto 7);
    variable b : bit_vector(2 to 1);
    function right_range(x : bit_vector) return boolean is
    begin
      return x'left = 2 and x'right = 1 and x'ascending;
    end function;"
    "assert right_range(a & b);",
  bench "concatenation-and-shift-ranges"
    "variable a : bit_vector(7 downto 4) := \"1011\";
    variable empty : bit_vector(6 downto 7);
    variable other : bit_vector(2 to 1);
    function bounds_match(x : bit_vector; l, r : integer) return boolean is
    begin
      return x'left = l and x'right = r;
    end function;
    function joined(x, y : bit_vector) return boolean is
    begin
      return bounds_match(x & y, 2, 1);
    end function;"
    "assert bounds_match(a & a, 0, 7);
    assert bounds_match(a & '0', 0, 4);
    assert bounds_match('1' & a, 0, 4);
    assert bounds_match('1' & '0', 0, 1);
    assert joined(empty, other);
    assert bounds_match(empty & a, 0, 3);
    assert bounds_match(a srl 1, 7, 4);
    assert bounds_match(a rol -17, 7, 4);
    assert (a sla 1) = \"0111\";
    assert (a sra 2) = \"1110\";
    assert (a sla -5) = \"1111\";
    assert (a sll integer'low) = \"0000\";
    assert (a ror -1) = \"0111\";
    assert (and empty) = '1' and (nor empty) = '1';
    assert (xor a) = '1' and (xnor a) = '0';",
  bench "attribute-slices"
    "variable a : bit_vector(7 downto 0) := \"11001010\";
    variable span : bit_vector(2 to 5);
    variable empty : bit_vector(1 downto 2);
    type grid is array (integer range <>, natural range <>) of bit;
    variable m : grid(0 to 1, 5 downto 2);"
    "assert bit_vector(a(span'reverse_range)) = \"0010\";
    a(m'range(2)) := \"1011\";
    assert a = \"11101110\";
    a(empty'range) := \"\";
    assert a(7) = '1';",
  bench "alias-positions"
    "variable a : bit_vector(7 downto 4) := \"1001\";
    alias v : bit_vector(1 to 4) is a;
    alias tail_bits : bit_vector(0 to 1) is v(3 to 4);
    alias copy_name is v;
    procedure set_first(variable x : inout bit_vector) is
      alias view : bit_vector(x'reverse_range) is x;
    begin
      assert view'left = x'right;
      view(view'left) := '0';
    end procedure;"
    "assert v'ascending and v'left = 1 and v'right = 4;
    v(2) := '1';
    assert a = \"1101\";
    tail_bits(0) := '1';
    assert a = \"1111\";
    set_first(copy_name);
    assert a = \"0111\";
    v(2 to 3) := \"00\";
    assert a = \"0001\";",
  bench "alias-formal-range"
    "procedure align(variable x : inout bit_vector; constant y : in bit_vector) is
      alias aligned : bit_vector(y'range) is x;
    begin
      aligned(y'range) := y(y'range);
      aligned(y'left) := '0';
    end procedure;
    variable a : bit_vector(1 to 3);
    constant b : bit_vector(5 downto 3) := \"101\";"
    "align(a, b);
    assert a = \"001\";",
  -- The inner array has its own direction. Copying a row preserves element order.
  bench "nested" nestedDecls
    "rows(i)(j) := '1';
    rows(1) := rows(-1);
    rows(-1)(4 downto 3) := \"01\";
    assert rows(1)(4) = '1';
    assert rows(-1)(3) = '1';
    assert rows(-1)(4) = '0';
    assert rows(-2 to 0)(-1)(3) = '1';",
  -- Rows descend and columns ascend. The destination reverses both directions.
  bench "matrix" matrixDecls
    "a(r, c) := '1';
    b := a;
    assert b(1, 5) = '1';
    assert b(2, 5) = '0';
    assert a'length(2) = 3;
    assert a'left(2) = -1;
    assert a'ascending(2);
    assert a = b;",
  -- Overlapping slices use the original right-hand value. A null slice touches no elements.
  bench "slices" slicesDecls
    "a(4 to 7) := a(3 to 6);
    assert a = \"11011\";
    a(4 to 6)(5) := '1';
    assert a = \"11111\";
    a(2 to 1) := a(9 to 8);
    if false then a(4 to 9) := a(1 to 6); end if;",
  -- A two-by-three matrix cannot fill a three-by-two target.
  bench "shapeMismatch" shapeMismatchDecls
    "b := a;" (some "array dimensions"),
  -- Capture the original index across a wait and preserve changes to another row.
  bench "copyBack" "type word is array (integer range <>) of bit;
    type memory is array (integer range <>) of word(5 downto 3);
    variable rows : memory(-2 to 1);
    variable i : integer := -1;
    procedure set_bit(variable a : out bit) is
    begin
      wait for 1 ns;
      rows(0)(3) := '1';
      i := 1;
      a := '1';
    end procedure;"
    "set_bit(rows(i)(4));
    assert rows(-1)(4) = '1';
    assert rows(0)(3) = '1';
    assert rows(1)(4) = '0';",
  -- Enumeration indices use declaration order.
  bench "enumeration" "type colour is (red, green, blue);
    type lut is array (colour) of natural;
    variable a : lut;
    variable i : colour := green;"
    "a(i) := 10;
    assert a(green) = 10;
    assert a(blue) = 0;",
  -- An index can be valid on the parent and invalid on a sliced target.
  bench "sliceIndexTarget" sliceIndexTargetDecls
    "a(2 to 3)(i) := '1';" (some "array index outside"),
  -- Reduced tc1416. The target and source share a type but differ in length.
  bench "lengthMismatch" "type word is array (integer range <>) of bit;
    variable a : word(1 to 3);
    variable b : word(5 to 8);"
    "a := b;" (some "array length"),
  -- Equality accounts for dimensions as well as element values.
  bench "differentShapes" shapeMismatchDecls
    "assert a /= b;",
  -- Different dimensions make the two arrays null. Both have no elements.
  bench "nullMatrices" "type grid is array (integer range <>, integer range <>) of bit;
    variable a : grid(3 to 2, 1 to 3);
    variable b : grid(1 to 3, 5 to 2);"
    "assert (a = b) /= (a /= b);
    if a /= b then
      report \"unequal null matrices\";
    end if;",
  -- An invalid column cannot spill into a valid row.
  bench "invalidColumn" matrixDecls
    "c := 2; a(r, c) := '1';" (some "array index outside"),
  -- An index can be valid on the parent and invalid on a sliced source.
  bench "sliceIndexRead" sliceIndexTargetDecls
    "assert a(2 to 3)(i) = '0';" (some "array index outside"),
  -- An unconstrained procedure formal inherits the bounds of its actual slice.
  bench "sliceFormal" "type word is array (integer range <>) of natural;
    variable a : word(3 to 7);
    procedure fill(variable part : inout word) is
    begin
      assert part'left = 4;
      assert part'length = 2;
      part(4) := 900;
    end procedure;"
    "fill(a(4 to 5));
    assert a(4) = 900;
    assert a(3) = 0;",
  -- Each dimension has its own nominal index type.
  bench "mixedIndices" "type colour is (red, green, blue);
    type grid is array (colour, 4 downto 2) of natural;
    variable a : grid;"
    "a(green, 3) := 42;
    assert a(green, 3) = 42;
    assert a(blue, 3) = 0;
    assert a'low(2) = 2;",
  -- Reduced tc1127. The slice narrows the outer index domain.
  bench "nestedIndex" nestedDecls
    "rows(-2) := rows(-1 to 0)(-2);" (some "array index outside"),
  -- Read a slice whose right endpoint lies outside the array.
  bench "sliceRead" slicesDecls
    "a(3 to 5) := a(6 to 8);" (some "array index outside"),
  -- Write a slice whose right endpoint lies outside the array.
  bench "sliceWrite" slicesDecls
    "a(6 to 8) := a(3 to 5);" (some "array index outside")]

/-- Keep parse and elaboration failures distinct from execution errors. -/
def check (test : Case) : IO Unit := do
  let file ← IO.ofExcept (SourceFile.ofText "fixture.vhdl" test.source)
  let design ← IO.ofExcept ((Semantic.Concurrent.elaborateFiles [file] {entity := "bench"}).mapError
    (SourceFile.formatDiagnostics [file] test.label))
  match Simulation.run design, test.failure with
  | .ok trace, none =>
    unless !trace.hasErrors && trace.messages.map (·.text) == #["completed"] do
      throw (IO.userError s!"{test.label}: {repr trace.messages}")
  | .ok _, some reason => throw (IO.userError s!"{test.label}: expected {reason}")
  | .error errors, expected =>
    unless expected.any (fun reason => errors.any fun e => e.code == .typeMismatch &&
        e.origin.span.isSome && e.message.contains reason) do
      throw (IO.userError s!"{test.label}: {repr errors}")

/-- Check each selection rule and the signal history of the scratchpad. -/
def run : IO Unit := do
  cases.forM check
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.Arrays.Scratchpad.source)
  let words := (trace.history "data_out").getD []
  let expected := ["0000", "1010", "0101", "1010"]
  let values := expected.map fun word =>
    Semantic.Value.array (word.toList.map fun c => .enumeration (if c == '1' then 1 else 0))
  unless !trace.hasErrors && words.map Prod.snd == values do
    throw (IO.userError s!"incorrect scratchpad readback: {repr words}")
  IO.println s!"Passed {cases.length} array simulations and scratchpad readback."

end LeanVHDLTest.ArrayTests
