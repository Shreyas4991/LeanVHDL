/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.Simulation.Composite

/-!
# Bounds of composite objects across subprogram calls

These designs use open array elements and record fields. They check the
index labels as well as the contents, since a reversed or renumbered word
can still compare equal to the expected bit pattern. Invalid designs
distinguish analysis errors from failures during elaboration or simulation.
-/

namespace LeanVHDLTest.CompositeBounds

open Composite

/-- Each object must establish both its address range and its word range. -/
private def memory : String :=
  "type words is array (integer range <>) of bit_vector;"

/-- Each payload carries its own data range. -/
private def payload : String :=
  "type payload is record
      valid : bit;
      data : bit_vector;
    end record;"

/-- Equal element counts can conceal a mismatch on both axes. -/
private def matrix : String :=
  "type grid is array (integer range <>, integer range <>) of bit;
    type wrapper is record
      data : grid;
    end record;"

/-- Nested aggregates supply the common word subtype. Explicit destination
bounds relabel the same bit positions without reversing their values. -/
private def aggregates : List Case := [
  design "open-words" (memory ++ "
    constant rom : words := (0 => x\"AB\", 1 => x\"CD\");
    constant copy : words(3 downto 2)(7 downto 0) := rom;") ""
    "assert rom(1) = x\"CD\" and rom(1)'left = 0;
    assert copy(2)'left = 7 and copy(2)(7 downto 4) = x\"C\";",
  design "matrix-of-words"
    "type table_t is array (integer range <>, integer range <>) of bit_vector;
    constant m : table_t(1 to 2, 1 to 2) := ((\"10\", \"01\"), (\"00\", \"11\"));" ""
    "assert m(1, 2)'length = 2 and m(2, 2) = \"11\";",
  design "mixed-word-directions" (memory ++ "
    constant a : bit_vector(3 downto 2) := \"10\";
    constant b : bit_vector(0 to 1) := \"01\";
    constant w : words := (0 => a, 1 => b);") ""
    "assert w(0)'left = 3 and w(1)'left = 3 and w(1)(2) = '1';",
  design "ragged-words" (memory ++ "
    constant d : words := (\"11\", \"101\");") "" ""
    (expected := .initialization "violates its subtype")]

/-- Exercise the elaboration evaluator and the process interpreter on the
same open formals. A literal alone would hide a reset to a zero-based range. -/
private def functions : List Case := [
  design "rom-function" (memory ++ "
    constant rom : words(0 to 1)(7 downto 0) := (x\"AB\", x\"01\");
    function top_bit(t : words; i : integer) return bit is
    begin
      return t(i)(t(i)'left);
    end function;
    constant msb : bit := top_bit(rom, 0);") ""
    "assert msb = '1' and top_bit(rom, 1) = '0';",
  design "record-result" (payload ++ "
    function pack(d : bit_vector) return payload is
    begin
      return (data => d, valid => '1');
    end function;
    constant a : bit_vector(4 downto 2) := \"101\";
    constant p : payload := pack(a);") ""
    "assert p.valid = '1' and p.data'left = 4;
    assert p.data(4 downto 3) = \"10\" and pack(a).data(3 downto 2) = \"01\";",
  bench "slice-logical-result"
    "function flip(b : bit_vector) return bit_vector is
    begin
      return not b;
    end function;
    function combine(a, b : bit_vector) return bit_vector is
    begin
      return a and b;
    end function;
    variable d : bit_vector(7 downto 0) := x\"F0\";
    variable mask : bit_vector(1 to 8) := x\"AB\";"
    "assert flip(d)(3 downto 0) = x\"F\";
    assert combine(d, mask)(7 downto 4) = x\"A\";",
  bench "activation-word-width" (memory ++ "
    function make(n : positive) return words is
      variable d : words(0 to 1)(n-1 downto 0) := (others => (others => '0'));
    begin
      d(0)(n-1) := '1';
      return d;
    end function;
    variable count : positive := 3;")
    "assert make(count)(0) = \"100\";
    count := 5;
    assert make(count)(0) = \"10000\";"]

/-- A suspended procedure keeps the selected caller object and its bounds.
The impure selector makes repeated evaluation observable. -/
private def procedures : List Case := [
  bench "suspended-word-output" (memory ++ "
    procedure put(variable a : out words) is
    begin
      wait for 1 ns;
      assert a'left = -1 and a(-1)'left = 7;
      a(-1) := x\"F2\";
      a(0) := x\"AB\";
    end procedure;
    variable d : words(-1 to 0)(7 downto 0);")
    "put(d);
    assert d(-1) = x\"F2\" and d(0) = x\"AB\";",
  bench "record-inout" (payload ++ "
    procedure toggle(variable p : inout payload) is
    begin
      assert p.data'left = 8;
      p.data(p.data'left) := not p.data(p.data'left);
    end procedure;
    variable obj : payload(data(8 to 11)) := ('0', \"0001\");")
    "toggle(obj);
    assert obj.data = \"1001\" and obj.valid = '0';",
  bench "selected-output" (payload ++ "
    " ++ memory ++ "
    procedure put(variable bits : out bit_vector) is
    begin
      assert bits'left = 5;
      bits := \"101\";
    end procedure;
    variable p : payload(data(5 downto 3));
    variable a : words(0 to 1)(5 downto 3);")
    "put(p.data);
    put(a(1));
    assert p.data = \"101\" and a(1) = \"101\";",
  bench "single-index-evaluation" (memory ++ "
    variable calls : natural := 0;
    impure function next_index return integer is
    begin
      calls := calls + 1;
      return calls;
    end function;
    procedure flip(variable a : inout bit_vector) is
    begin
      a := not a;
    end procedure;
    variable buf : words(1 to 2)(3 downto 1) := (\"101\", \"111\");")
    "flip(buf(next_index));
    assert calls = 1 and buf(1) = \"010\" and buf(2) = \"111\";"]

/-- Concatenation determines its own outer range and carries the word
range into an immediate selection or an unconstrained constant. -/
private def concatenation : Case :=
  design "concatenated-words"
    "type data_array is array (natural range <>) of bit_vector;
    function duplicate(a : data_array) return data_array is
    begin
      return a & a;
    end function;
    constant a : data_array(0 to 1)(3 downto 0) := (x\"A\", x\"B\");
    constant d : data_array := a & a;" ""
    "assert d(3)(3 downto 2) = \"10\";
    assert duplicate(a)(2)(2 downto 0) = \"010\";"

/-- A signal formal shares the driver's leaves. Its field uses the
actual signal's descending range before and after the assignment. -/
private def signalParameter : Case :=
  design "record-signal-parameter" (payload ++ "
    signal r : payload(data(4 downto 1)) := ('0', \"0001\");
    procedure write_word(signal p : inout payload) is
    begin
      assert p.data'left = 4;
      p.data <= not p.data;
    end procedure;") ""
    "write_word(r);
    wait for 1 ns;
    assert r.data = \"1110\";"

/-- The inward conversion reads the same element that receives the
outward conversion after a wait. A second index evaluation changes both. -/
private def convertedParameter : Case :=
  bench "converted-index"
    "type nums is array (1 to 2) of real;
    variable calls : natural := 0;
    impure function next_index return integer is
    begin
      calls := calls + 1;
      return calls;
    end function;
    function scale(i : integer) return real is
    begin
      return real(i * 2);
    end function;
    procedure change(x : inout integer) is
    begin
      wait for 1 ns;
      x := x + 1;
    end procedure;
    variable buf : nums := (3.0, 5.0);"
    "change(scale(x) => integer(buf(next_index)));
    assert calls = 1 and buf(1) = 8.0 and buf(2) = 5.0;"

/-- Only contexts that provide actual constraints may supply missing ranges.
A change of labels cannot change a dimension length or the nominal type. -/
private def invalid : List Case := [
  design "open-record-signal" (payload ++ "
    signal p : payload;") "" "" (expected := .reject "fully constrained subtype"),
  bench "open-word-variable" (memory ++ "
    variable d : words(1 to 3);") "" (.reject "fully constrained subtype"),
  bench "open-record-allocator" (payload ++ "
    type ptr is access payload;
    variable p : ptr := new payload;") "" (.reject "allocator requires a fully constrained subtype"),
  design "distinct-array-types" (memory ++ "
    type other is array (integer range <>) of bit_vector;
    constant a : words(1 to 2)(0 to 1) := (\"10\", \"01\");
    constant b : other(1 to 2)(0 to 1) := a;") "" ""
    (expected := .reject "expected type"),
  design "wrong-result-length"
    "subtype pair is bit_vector(0 to 1);
    function small(a : bit_vector) return pair is
    begin
      return a;
    end function;
    constant b : boolean := small(\"010\") = \"010\";" "" ""
    (expected := .initialization "violates its declared subtype"),
  design "matrix-field-initializer" (matrix ++ "
    constant a : wrapper(data(1 to 2, 1 to 3)) := (data => (others => (others => '0')));
    constant b : wrapper(data(1 to 3, 1 to 2)) := a;") "" ""
    (expected := .initialization "array dimensions"),
  bench "matrix-field-assignment" (matrix ++ "
    variable a : wrapper(data(1 to 2, 1 to 3));
    variable b : wrapper(data(1 to 3, 1 to 2));")
    "a := b;" (.bounds "array dimensions")]

/-- Cases shared by the native suite and the optional GHDL comparison. -/
def cases : List Case :=
  aggregates ++ functions ++ procedures ++ [concatenation, signalParameter, convertedParameter] ++ invalid

end LeanVHDLTest.CompositeBounds
