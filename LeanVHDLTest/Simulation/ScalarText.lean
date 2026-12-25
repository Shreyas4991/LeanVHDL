/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL.Standard.RealFormat

/-!
# Scalar conversion and formatted output tests

The benches use constants, generic values and process variables to exercise
the same conversion at different stages. A separate bench isolates the
TEXTIO overload so a missing declaration cannot mask a formatting error.
-/

namespace LeanVHDLTest.LanguageTests

/-- Conversion uses the declared primary unit and enumeration spelling. -/
def scalarText := r#"entity bench is
  generic (spelling : string := "2 cm");
end entity;

architecture rtl of bench is
  type distance is range -10000 to 10000 units
    mm;
    cm = 10 mm;
  end units;
  type state is (Idle, Busy);
  type glyph is ('a', 'Z');
  type word is array (integer range <>) of glyph;
  constant scale : distance := distance'value(spelling);
  constant count : integer := integer'value(" -16#A# ");
begin
  process
    variable mode : state := Busy;
    variable d : distance := scale;
    variable c : character := 'Q';
    variable letters : word(3 downto 2) := "Za";
  begin
    assert to_string(letters) = "Za" severity failure;
    assert to_string(character'val(9)) = (1 => ht) severity failure;
    assert count = -10 and to_string(count) = "-10" severity failure;
    assert to_string(mode) = "busy" and state'value("iDLe") = Idle severity failure;
    assert character'image(c) = "'Q'" and to_string(c) = "Q" severity failure;
    assert d = 20 mm and distance'image(d) = "20 mm" severity failure;
    assert distance'value(distance'image(d)) = d severity failure;
    assert real'value("1.25E+1") = 12.5 severity failure;
    assert to_string(1500 ps, unit => ns) = "1.5 ns" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The order of a descending range affects LEFTOF and RIGHTOF.
VAL also accepts positions from a user-defined integer type. -/
def scalarRanges := r#"entity bench is
  generic (top : integer := 4);
end entity;

architecture rtl of bench is
  subtype window is integer range top downto 2;
  type slot is range 0 to 10;
  subtype letters is character range 'a' to 'c';
  constant first : integer := window'value("4");
begin
  process
    variable n : integer := 3;
    variable k : slot := 2;
  begin
    assert window'leftof(n) = first and window'rightof(n) = 2 severity failure;
    assert window'succ(n) = 4 and window'pred(n) = 2 severity failure;
    assert window'val(k) = 2 and window'pos(n) = 3 severity failure;
    assert letters'pos('a') = 97 and letters'val(99) = 'c' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Each invalid expression is evaluated independently. A completed
report means the simulator missed the constraint on the attribute prefix.
The generic bound keeps the checks active during elaboration. -/
def invalidScalarRanges : List (String × String) :=
  let template := r#"entity bench is
  generic (top : integer := 4);
end entity;

architecture rtl of bench is
  subtype window is integer range top downto 2;
  subtype fraction is real range 0.0 to 1.0;
  subtype empty is integer range 1 to 0;
  subtype letters is character range 'a' to 'c';
begin
  process
    variable n : integer := 5;
    variable t : string(1 to 1) := "5";
  begin
    assert @TEST@ severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#
  let cases := [
    ("rangeValue", "window'value(t) = 5"), ("rangeVal", "window'val(n) = 5"),
    ("rangePos", "window'pos(n) = 5"), ("rangeImage", "window'image(n) = \"5\""),
    ("rangePred", "window'pred(2) = 1"), ("rangeSucc", "window'succ(4) = 5"),
    ("rangeLeft", "window'leftof(4) = 5"), ("rangeRight", "window'rightof(2) = 1"),
    ("rangeOperand", "window'pred(n) = 4"), ("rangeReal", "fraction'value(\"1.1\") = 1.1"),
    ("rangeNull", "empty'val(1) = 1"), ("rangeEnum", "letters'pos('z') = 122")]
  cases.map fun (name, test) => (name, template.replace "@TEST@" test)

/-- Rounding precedes the choice between fixed and scientific notation. -/
def realText := r#"entity bench is
end entity;

architecture rtl of bench is
  constant text : string := to_string(12.375, format => "%.2E");
begin
  process
    variable x : real := 1.25;
  begin
    assert text'left = 1 and text'right = 8 severity failure;
    assert text = "1.24E+01" severity failure;
    assert to_string(x, digits => 3) = "1.250" severity failure;
    assert to_string(x, "%+06.1f") = "+001.2" severity failure;
    assert to_string(-x, "%-6.2f") = "-1.25 " severity failure;
    assert to_string(999.5, "%.3g") = "1e+03" severity failure;
    assert to_string(0.0, "%#.3G") = "0.00" severity failure;
    assert to_string(0.00001, "%.1e") = "1.0e-05" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A positive exponent requires an explicit sign in default output (§5.7).
An IMAGE attribute has its own rules under §16.2. -/
def realExponent := r#"use std.textio.all;

entity bench is
end entity;

architecture rtl of bench is
begin
  process
    variable row : line;
  begin
    write(row, 10.0);
    assert row.all = "1.0e+1" and to_string(10.0) = "1.0e+1"
      report "missing signed exponent" severity failure;
    assert to_string(0.0, digits => 0) = "0.0e+0" severity failure;
    assert real'value(real'image(10.0)) = 10.0 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The FORMAT parameter replaces the ordinary justification options. -/
def writeFormat := r#"use std.textio.all;

entity bench is
end entity;

architecture rtl of bench is
begin
  process
    variable l : line;
    variable x : real := 1.25;
  begin
    write(l, string'("x="));
    write(l, x, format => "%+.1f");
    write(l, 12.375, "%9.2E");
    assert l.all = "x=+1.2 1.24E+01" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Reject invalid conversion syntax and enforce output limits before padding. -/
def invalidFormats : IO Unit := do
  for spec in ["%*f", "%.*f", "%lf", "%s", "%f%f", "value=%g", "%999999g", "%.80f"] do
    if (LeanVHDL.ResolvedCore.Semantic.RealFormat.render 1 spec 32).isOk then
      throw (IO.userError s!"unexpectedly accepted REAL format {spec}")

end LeanVHDLTest.LanguageTests
