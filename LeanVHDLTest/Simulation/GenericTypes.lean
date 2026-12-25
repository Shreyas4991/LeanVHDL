/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Simulation.Composite

/-!
# Subtypes passed to generic packages and functions

These designs check the constraints seen inside each instance. Named and
positional forms use the same subtype rules. The negative cases distinguish
a wrong kind of actual from an invalid constraint on a valid type mark.
-/

namespace LeanVHDLTest.GenericTypes

open Composite

/-- Both a scalar object and the elements of a composite can depend on the formal type. -/
private def header : String :=
  "package store is
  generic (type item);
  subtype element is item;
  type pair is array (0 to 1) of item;
end package;"

/-- Instantiate one package twice with distinct directions and caller-local bounds. -/
private def vectorBounds : Case :=
  design "vectorBounds"
    "constant width : integer := 4;
  package a is new work.store generic map (item => bit_vector(width downto 1));
  package b is new work.store generic map (bit_vector(3 to 5));
  constant x : a.pair := (\"1000\", \"0111\");
  constant y : b.element := \"001\";" ""
    "assert x(0)'left = 4 and x(0)'right = 1 and x(0)(4) = '1' severity failure;
    assert y'left = 3 and y'right = 5 and y(5) = '1' severity failure;" header

/-- Keep the direction of each dimension when indexing a two-dimensional generic actual. -/
private def matrixBounds : Case :=
  design "matrixBounds"
    "type matrix is array (natural range <>, natural range <>) of bit;
  package a is new work.store generic map (matrix(1 to 2, 5 downto 4));
  constant x : a.element := (('1','0'),('0','1'));" ""
    "assert x'left(2) = 5 and x(2, 4) = '1' severity failure;" header

/-- A nested procedure writes the enclosing generic function’s constrained local variable. -/
private def capturedItem : Case :=
  design "capturedItem"
    "function ident generic (type t) parameter (x : t) return t is
    variable tmp : t;
    procedure set_value is
    begin
      tmp := x;
    end procedure;
  begin
    set_value;
    return tmp;
  end function;
  function echo is new ident generic map (t => bit_vector(6 downto 4));
  constant v : bit_vector := echo(\"101\");" ""
    "assert v'left = 6 and v'right = 4 and v = \"101\" severity failure;" ""

/-- The record field is constrained directly in the generic map. -/
private def fieldConstraint : Case :=
  design "fieldConstraint"
    "type frame is record
    data : bit_vector;
  end record;
  package a is new work.store generic map (frame(data(5 downto 3)));
  constant x : a.element := (data => \"110\");" ""
    "assert x.data'left = 5 and x.data'right = 3 and x.data = \"110\" severity failure;" header

/-- Move the same record constraint into a local subtype declaration as a control. -/
private def namedRecord : Case :=
  design "namedRecord"
    "type frame is record
    data : bit_vector;
  end record;
  subtype local_type is frame(data(5 downto 3));
  package a is new work.store generic map (local_type);
  constant x : a.element := (data => \"110\");" ""
    "assert x.data'left = 5 and x.data'right = 3 and x.data = \"110\" severity failure;" header

/-- A named scalar actual supplies both the default value and the upper bound. -/
private def namedRange : Case :=
  design "namedRange"
    "package a is new work.store generic map (item => integer range 2 to 7);
  signal x : a.element;" ""
    "assert x = 2 and a.element'high = 7 severity failure;" header

/-- Check the same scalar range supplied by position. -/
private def positionalRange : Case :=
  design "positionalRange"
    "package a is new work.store generic map (integer range 2 to 7);
  signal x : a.element;" ""
    "assert x = 2 and a.element'high = 7 severity failure;" header

/-- A declared subtype must give the same result as the inline scalar range. -/
private def namedScalar : Case :=
  design "namedScalar"
    "subtype local_type is integer range 2 to 7;
  package a is new work.store generic map (item => local_type);
  signal x : a.element;" ""
    "assert x = 2 and a.element'high = 7 severity failure;" header

/-- Reject an index constraint applied to a scalar type. -/
private def indexOnInteger : Case :=
  design "indexOnInteger"
    "package a is new work.store generic map (integer(3 downto 0));" ""
    "null;" header
    (.reject "element constraint requires an array or record")

/-- An integer literal cannot stand in for a type. -/
private def literalAsType : Case :=
  design "literalAsType"
    "package a is new work.store generic map (42);" ""
    "null;" header
    (.reject "expected a subtype indication for a generic type")

/-- A subtype indication cannot supply the value of a generic constant. -/
private def typeAsValue : Case :=
  design "typeAsValue"
    "package a is new work.store generic map (integer range 1 to 5);" ""
    "null;" "package store is
  generic (n : integer);
end package;"
    (.reject "subtype indication requires a generic type formal")

/-- Shared native and optional GHDL checks. -/
def cases : List Case := [
  vectorBounds, matrixBounds, capturedItem, fieldConstraint, namedRecord, namedRange,
  positionalRange, namedScalar, indexOnInteger, literalAsType, typeAsValue]

end LeanVHDLTest.GenericTypes
