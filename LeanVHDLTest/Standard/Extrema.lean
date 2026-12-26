/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.Simulation.Composite

/-!
# Predefined minimum and maximum in VHDL-2008

These designs check scalar overloads, lexicographic array comparisons and
reductions. Equal arrays with distinct bounds expose which operand a function
returns. Null arrays expose the subtype used for the reduction identity.
-/

namespace LeanVHDLTest.Extrema

open Composite

/-- Literal-only expressions need an interpretation before the outer comparison.
Enumeration order follows the declaration, independently of spelling. -/
def scalars : Case :=
  bench "scalarExtrema"
    "type fruit is (pear, apple, lemon);
    type score is range -20 to 20;
    constant best : score := maximum(-1, 3);
    constant delay_time : time := minimum(1 ns, 900 ps);"
    "assert maximum(3, 7) = 7 and minimum(3, 7) = 3 severity failure;
    assert minimum(2.5, 1.25) = 1.25 and maximum(2.5, 1.25) = 2.5 severity failure;
    assert maximum(pear, apple) = apple and minimum(lemon, pear) = pear severity failure;
    assert maximum(false, true) and best = 3 severity failure;
    assert delay_time = 900 ps and maximum(1 ns, 900 ps) = 1 ns severity failure;"

/-- Positional and named calls designate the same predefined declarations. -/
def named : Case :=
  bench "namedExtrema"
    "constant low : integer := minimum(r => 3, l => 7);"
    "assert low = 3 severity failure;"

/-- The single argument of a reduction has the formal name L. -/
def namedReduction : Case :=
  bench "namedReduction"
    "constant a : integer_vector := (3, 7);"
    "assert maximum(l => a) = 7 severity failure;"

/-- A local function can hide the implicit INTEGER profile without changing
the explicitly selected declaration in STANDARD. -/
def shadow : Case :=
  bench "localExtrema"
    "function maximum(l, r : integer) return integer is
    begin
      return l + r;
    end function;
    variable a : integer := 3;
    variable b : integer := 7;"
    "assert maximum(a, b) = 10 severity failure;
    assert std.standard.maximum(a, b) = 7 severity failure;"

/-- Distinguish array reduction from binary lexicographic selection. -/
def reductions : Case :=
  bench "arrayExtrema"
    "type fruit is (pear, apple, lemon);
    type basket is array (integer range <>) of fruit;
    variable f : basket(8 downto 6) := (apple, lemon, pear);
    variable i : integer_vector(0 to 2) := (3, -7, 9);
    variable t : time_vector(0 to 1) := (2 ns, 500 ps);
    variable r : real_vector(0 to 1) := (1.5, -0.5);
    variable v : bit_vector(2 downto 0) := \"101\";"
    "assert minimum(f) = pear and maximum(f) = lemon severity failure;
    assert minimum(i) = -7 and maximum(i) = 9 severity failure;
    assert minimum(t) = 500 ps and maximum(t) = 2 ns severity failure;
    assert minimum(r) = -0.5 and maximum(r) = 1.5 severity failure;
    assert minimum(v) = '0' and maximum(v) = '1' severity failure;
    assert maximum(v, \"011\") = v and minimum(v, \"10\") = \"10\" severity failure;
    i(0) := 17;
    assert maximum(i) = 17 severity failure;"

/-- Both constant initialization and process evaluation use the constrained
element subtype. A descending range has its high bound on the left. -/
def empty : Case :=
  design "emptyExtrema"
    "subtype small is integer range 9 downto 2;
    type vec is array (integer range <>) of small;
    constant a : vec(1 to 0) := (others => 2);
    constant high : integer := minimum(a);
    signal b : bit_vector(1 to 0);" ""
    "assert high = 9 and maximum(a) = 2 severity failure;
    assert minimum(b) = '1' and maximum(b) = '0' severity failure;"

/-- Equal arrays select the right argument for MINIMUM and the left for
MAXIMUM. Passing the result to FIRST makes its bounds observable. -/
def bounds (objects : String) : Case :=
  bench (objects ++ "Extrema")
    (s!"type vec is array (integer range <>) of integer;
    {objects} a : vec(7 downto 6) := (3, 5);
    {objects} b : vec(3 to 4) := (3, 5);
    function first(v : vec) return integer is
    begin
      return v'left;
    end function;")
    "assert first(minimum(a,b)) = 3 severity failure;
    assert first(maximum(a,b)) = 7 severity failure;"

/-- IEEE package comparisons still treat signed arrays as numbers. Unary
reductions compare individual logic levels in enumeration order. -/
def ieee : Case :=
  design "logicExtrema"
    "signal a : signed(2 downto 0) := \"101\";
    signal b : signed(2 downto 0) := \"001\";
    signal v : std_logic_vector(3 downto 0) := \"U01H\";" ""
    "assert maximum(a, b) = b severity failure;
    assert minimum(a) = '0' and maximum(a) = '1' severity failure;
    assert minimum(v) = 'U' and maximum(v) = 'H' severity failure;"
    "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;"

/-- The reduction must visit only the selected positions. The largest
element of the original vector lies outside the slice. -/
def slice : Case :=
  bench "sliceExtrema"
    "variable v : integer_vector(2 downto 0) := (1, 3, 5);"
    "assert maximum(v(2 downto 1)) = 3 severity failure;"

/-- REAL and TIME reductions use their own bounds on null arrays. -/
def nullScalars : Case :=
  bench "nullScalarExtrema"
    "variable t : time_vector(1 to 0);
    variable r : real_vector(1 to 0);"
    "assert minimum(t) = time'high and maximum(t) = time'low severity failure;
    assert minimum(r) = real'high and maximum(r) = real'low severity failure;"

/-- Binary comparisons require discrete elements. Reductions require one dimension. -/
def cases : List Case := [
  scalars, named, namedReduction, shadow, reductions, empty, bounds "constant", bounds "variable",
  ieee, slice, nullScalars,
  bench "matrixExtrema"
    "type matrix is array (1 to 2, 1 to 2) of integer;
    variable a : matrix;
    variable x : integer;"
    "x := minimum(a);" (.reject "no compatible subprogram overload"),
  bench "realPairExtrema"
    "variable a : real_vector(1 to 2);"
    "a := maximum(a, a);" (.reject "no compatible subprogram overload")]

end LeanVHDLTest.Extrema
