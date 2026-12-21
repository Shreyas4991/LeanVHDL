/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Regression tests for arithmetic, TEXTIO and implicit signal timing

Small designs isolate the rules that distinguish plausible simulation results.
The expected records are fixed independently of the optional GHDL comparisons.
The timing tests sample both on the expiry cycle and in subsequent cycles.
-/

namespace LeanVHDLTest.Conformance

open LeanVHDL.VHDLFrontEnd

/-- Parse a generated bench with the same frontend used for a source file. -/
def parseBench (source : String) : IO CST.Tree := do
  match parse .design source with
  | .ok tree => return tree
  | .error e => throw (IO.userError (e.format source))

/-- A regression checks the complete output of a bench in order. -/
structure Case where
  /-- Unique name printed on failure and used by the comparison driver. -/
  label : String
  /-- One design with top-level entity `bench`. -/
  tree : CST.Tree
  /-- Exact TEXTIO output, including any unread suffix. -/
  expected : List String
  /-- One item per input line, without a line terminator. -/
  input : List String := []

/-- Signed division at the most negative four-bit value and one bit beyond. -/
vhdl boundary where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable row : line;
      variable a : signed(3 downto 0) := "1000";
      variable b : signed(3 downto 0) := "1111";
      variable n : integer := -8;
    begin
      write(row, a / 8);
      write(row, n / b);
      write(row, (n * 2) / b);
      writeline(output, row);
      wait;
    end process;
  end architecture;
end vhdl

/-- A scalar dividend requiring more bits than the unsigned divisor. -/
vhdl remWide where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable row : line;
      variable n : natural := 16;
      variable v : unsigned(3 downto 0) := "0011";
    begin
      write(row, n rem v);
      writeline(output, row);
      wait;
    end process;
  end architecture;
end vhdl

/-- Physical literals with sub-femtosecond remainders in two units. -/
vhdl literal where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable row : line;
      variable t : time := 1.75 fs;
    begin
      write(row, 0.25 fs);
      write(row, t);
      write(row, -1.75 fs);
      write(row, 0.0000009 ns);
      writeline(output, row);
      wait;
    end process;
  end architecture;
end vhdl

/-- Integer and real scaling, physical remainders, ratios and explicit conversions. -/
vhdl physical where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable row : line;
      variable t : time := -5 fs;
      variable i : integer := -5;
    begin
      write(row, t / 3);
      write(row, string'("|"));
      write(row, t / 3.0);
      write(row, string'("|"));
      write(row, t * 0.5);
      write(row, string'("|"));
      write(row, t mod 3 fs);
      write(row, string'("|"));
      write(row, t rem 3 fs);
      write(row, string'("|"));
      write(row, t / 2 fs);
      write(row, string'("|"));
      write(row, integer(real(i) * 0.5));
      write(row, string'("|"));
      writeline(output, row);
      wait;
    end process;
  end architecture;
end vhdl

/-- Array order follows element positions across opposite index directions. -/
vhdl ordering where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable row : line;
      variable a0 : bit_vector(1 to 3) := "001";
      variable b0 : bit_vector(2 downto 1) := "01";
      variable a1 : std_logic_vector(1 to 3) := "0X1";
      variable b1 : std_logic_vector(2 downto 1) := "01";
      variable a2 : string(1 to 3) := "abc";
      variable b2 : string(2 downto 1) := "ab";
    begin
      write(row, a0 = b0);
      write(row, a0 < b0);
      write(row, a0 > b0);
      write(row, a0 <= b0);
      write(row, a0 >= b0);
      writeline(output, row);
      write(row, a1 = b1);
      write(row, a1 < b1);
      write(row, a1 > b1);
      write(row, a1 <= b1);
      write(row, a1 >= b1);
      writeline(output, row);
      write(row, a2 = b2);
      write(row, a2 < b2);
      write(row, a2 > b2);
      write(row, a2 <= b2);
      write(row, a2 >= b2);
      writeline(output, row);
      wait;
    end process;
  end architecture;
end vhdl

/-- Read every input line and preserve both GOOD and the rest of the line.
The value of a failed READ is unspecified, so only successful reads print it. -/
private def fields (label subtypeName : String) (rows : List (String × String)) : IO Case := do
  let format := if subtypeName == "real" then ", digits => 4" else ""
  let tree ← parseBench s!"use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable row, s : line;
    variable x : {subtypeName};
    variable good : boolean;
  begin
    for i in 1 to {rows.length} loop
      readline(input, s);
      read(s, x, good);
      write(row, good);
      if good then
        write(row, x{format});
      end if;
      write(row, string'(\"|\"));
      write(row, s.all);
      writeline(output, row);
    end loop;
    wait;
  end process;
end architecture;"
  return {label, tree, input := rows.map Prod.fst, expected := rows.map Prod.snd}

/-- Sample a new transaction at the expiry of a two-nanosecond interval.
Repeating a value restarts QUIET alone. Changing it also restarts STABLE. -/
def expiry (repeatValue : Bool) (atNs : Nat := 4) : IO CST.Tree :=
  let level := if repeatValue then '1' else '0'
  parseBench s!"use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
  signal p : bit := '0';
begin
  p <= transport '1' after 2 ns, '{level}' after {atNs} ns;
  process
    variable row : line;
  begin
    for i in 1 to 7 loop
      wait for 1 ns;
      write(row, p'active);
      write(row, p'event);
      write(row, p'quiet(2 ns));
      write(row, p'stable(2 ns));
      writeline(output, row);
    end loop;
    wait;
  end process;
end architecture;"

/-- Expected results from the VHDL-2008 rules and IEEE package declarations. -/
def cases : IO (List Case) := do
  let changed ← expiry false
  let repeated ← expiry true
  let ints ← fields "integerRead" "integer" [
    ("1_003", "true1003|"), ("10E2", "true1000|"), ("2#101#", "true5|"),
    ("16#FF#", "true255|"), ("-001", "true-1|"), ("-00004", "true-4|"),
    ("-", "false|-"), ("+", "false|+"), ("  ", "false|  "), (" 5 6", "true5| 6"),
    ("2E-3", "false|2E-3"), ("11e+", "false|11e+"), ("-12__3", "false|-12__3")]
  let times ← fields "timeRead" "time" [
    ("0.01 ns", "true0.01 ns|"), ("0.012 ns", "true0.012 ns|"), ("10 hr", "false|10 hr"),
    ("2ns", "false|2ns"), ("0.5 fs", "true0 ns|"), ("1.0e2 ns", "true100 ns|"),
    (" 10_000 fs", "true0.01 ns|"), ("1 fsx", "false|1 fsx"), ("1 ns1", "false|1 ns1"),
    ("fs", "true0.000001 ns|"), ("-us", "true-1000 ns|"), ("1e3 fs", "true0.001 ns|"),
    ("1.9 fs", "true0.000001 ns|"), ("-1.6 fs", "true-0.000001 ns|"),
    (" 10   ns", "true10 ns|"), ("1.1 ns 2 ns", "true1.1 ns| 2 ns")]
  let bits ← fields "bitRead" "bit_vector(4 downto 0)" [
    ("10_001", "true10001|"), ("10101!", "true10101|!"), ("1__0101", "false|1__0101")]
  let reals ← fields "realRead" "real" [
    ("1_0.3", "true10.3000|"), ("1.2_3", "true1.2300|"), ("1.0E2", "true100.0000|"),
    ("2#1.1#", "true1.5000|"), ("1.2e+2", "true120.0000|"), ("+.6", "false|+.6"),
    ("1.5E3!", "true1500.0000|!")]
  return [
    {label := "boundary", tree := boundary, expected := ["000010001000"]},
    {label := "remWide", tree := remWide, expected := ["0001"]},
    {label := "literal", tree := literal, expected := ["0 ns0.000001 ns-0.000001 ns0 ns"]},
    {label := "physical", tree := physical, expected :=
      ["-0.000001 ns|-0.000002 ns|-0.000003 ns|0.000001 ns|-0.000002 ns|-2|-3|"]},
    {label := "ordering", tree := ordering, expected :=
      ["falsetruefalsetruefalse", "falsetruefalsetruefalse", "falsefalsetruefalsetrue"]},
    {label := "expiryChange", tree := changed, expected :=
      ["falsefalsetruetrue", "truetruefalsefalse", "falsefalsefalsefalse", "truetruefalsefalse",
       "falsefalsefalsefalse", "falsefalsetruetrue", "falsefalsetruetrue"]},
    {label := "expiryRepeat", tree := repeated, expected :=
      ["falsefalsetruetrue", "truetruefalsefalse", "falsefalsefalsefalse", "truefalsefalsetrue",
       "falsefalsefalsetrue", "falsefalsetruetrue", "falsefalsetruetrue"]},
    ints, times, bits, reals]

/-- Require each expected record even on platforms without a second simulator. -/
def run : IO Unit := do
  let fixtures ← cases
  for test in fixtures do
    let result ← IO.ofExcept (LeanVHDL.trace test.tree (limits := {inputLines := test.input}))
    unless !result.hasErrors && result.outputLines.toList == test.expected do
      throw (IO.userError s!"{test.label} expected {test.expected}, got {result.outputLines}")
  IO.println s!"Passed {fixtures.length} VHDL conformance regressions."

end LeanVHDLTest.Conformance
