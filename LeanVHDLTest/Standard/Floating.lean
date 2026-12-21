/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Arithmetic.FloatingPrecision

/-!
# Floating-point arithmetic regressions

An integer model checks each pair of finite seven-bit words independently
of the package evaluator. VHDL examples exercise the conversion boundary,
special values, instance settings and the signal path to Infoview and VCD.
-/

namespace LeanVHDLTest.FloatingTests

open LeanVHDL LeanVHDL.ResolvedCore

/-- Identify the operation and operands on failure. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- All unsigned seven-bit magnitudes are integral multiples of 1/32.
Include a virtual next binade at 16 to test rounding into infinity. -/
private def ticks (n : Nat) : Nat :=
  if n < 8 then n else (8 + n % 8) * 2 ^ (n / 8 - 1)

/-- Compare the exact product or sum, scaled by 1024, with the two
neighbors on the representable grid. Even indices win ties. -/
private def nearest (v : Int) (negativeZero : Bool) : Nat := Id.run do
  let mut lo := 0
  let mut hi := 56
  for _ in [:6] do
    let mid := (lo + hi) / 2
    if 32 * ticks mid ≤ v.natAbs then lo := mid else hi := mid
  let middle := 16 * (ticks lo + ticks hi)
  let n := if v.natAbs > middle || (v.natAbs == middle && lo % 2 == 1) then hi else lo
  return if v < 0 || (v == 0 && negativeZero) then n + 64 else n

/-- Check 112² finite operand pairs, including signed zeros and subnormals. -/
private def checkFinite : IO Unit := do
  let codes := (List.range 128).filter (· % 64 < 56)
  let signed := fun (n : Nat) => if n ≥ 64 then -Int.ofNat (ticks (n % 64)) else Int.ofNat (ticks n)
  let word := fun (n : Nat) => ({
    type := Semantic.Builtin.logicVector
    value := .array (Semantic.Numeric.encode 7 n)
    format := some ⟨3,-3⟩} : Semantic.Fixed.Input)
  for i in codes do
    for j in codes do
      let x := signed i
      let y := signed j
      for (op, expected) in [("+", nearest ((x+y)*32) (i == 64 && j == 64)),
          ("-", nearest ((x-y)*32) (i == 64 && j == 0)),
          ("*", nearest (x*y) ((i ≥ 64) != (j ≥ 64)))] do
        let out ← IO.ofExcept (Semantic.Floating.arithmetic op [word i, word j] {})
        ensure (out.value == (word expected).value && out.message.isNone)
          s!"seven-bit {i} {op} {j} expected {expected}, got {repr out.value}"

/-- Binary32 arithmetic, square root, multiply-add and classification. -/
vhdl base where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal x : float32 := to_float(1.5, 8, 23);
    signal y : float32 := to_float(-0.25, 8, 23);
  begin
    process
    begin
      report to_string(x);
      report to_hstring(y);
      report to_hstring(x+y);
      report to_hstring(x-y);
      report to_hstring(x*y);
      report to_hstring(x/y);
      report to_hstring(x rem y);
      report to_hstring(x mod y);
      report to_hstring(sqrt(x));
      report to_hstring(mac(x,y,x));
      report to_hstring(reciprocal(x));
      report to_hstring(scalb(x,2));
      report integer'image(to_integer(x));
      report valid_fpstate'image(classfp(x));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Break a word into its fields and reconstruct it through both fraction overloads. -/
vhdl parts where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all; use ieee.fixed_pkg.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable x : float32 := to_float(-1.75,8,23);
      variable frac : unsigned(23 downto 0);
      variable uf : ufixed(0 downto -23);
      variable expo : signed(7 downto 0);
      variable s : std_logic;
    begin
      break_number(x, true, true, frac, expo, s);
      report to_string(frac);
      report integer'image(to_integer(expo));
      report to_string(s);
      report to_hstring(normalize(frac, expo, s, '0', 8, 23, round_nearest, true, 0));
      break_number(x, true, true, uf, expo, s);
      report to_string(uf);
      report to_hstring(normalize(uf, expo, s, '0', 8, 23));
      report to_string(to_sfixed(x, 2, -3));
      report to_hstring(to_float(to_sfixed(x, 2, -3), 8, 23));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Read back all three TEXTIO representations and parse binary and hex strings. -/
vhdl io where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable x : float32 := to_float(1.75,8,23);
      variable z : float32;
      variable l : line;
      variable ok : boolean;
    begin
      write(l,x);
      report l.all;
      read(l,z,ok);
      report boolean'image(ok);
      report to_hstring(z);
      hwrite(l,x);
      report l.all;
      hread(l,z,ok);
      report boolean'image(ok);
      report to_string(z);
      owrite(l,x);
      report l.all;
      oread(l,z,ok);
      report boolean'image(ok);
      report to_hstring(z);
      report to_string(from_hstring("3F800000",8,23));
      report to_hstring(from_string("0:01111111:00000000000000000000000",x));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- An instance with a five-bit fraction and truncation toward zero. -/
vhdl custom where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all;  use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    package small is new ieee.float_generic_pkg
      generic map (float_exponent_width => 4, float_fraction_width => 5, float_round_style => round_zero,
                   fixed_pkg => ieee.fixed_pkg);
    use small.all;
    signal a : float(4 downto -5) := to_float(1.9375);
  begin
    process
    begin
      report to_string(a);
      report to_hstring(a/3);
      report to_string(to_float(1.999));
      report to_string(to_float(-1.999));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Products and quotients whose last binary128 bit matters. -/
vhdl wide where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable a : float128 := from_hstring("3FFF0000000000000000000000000001",15,112);
      variable b : float128 := to_float(3,15,112);
    begin
      report to_hstring(a);
      report to_hstring(b);
      report to_hstring(a+b);
      report to_hstring(a-b);
      report to_hstring(a*b);
      report to_hstring(a/b);
      report to_hstring(sqrt(a));
      report to_hstring(mac(a,b,-a));
      report to_hstring(to_float32(a));
      report to_hstring(to_float64(a));
      report to_hstring(to_float128(to_float64(a)));
      report to_hstring(realtobits(-1.5));
      report boolean'image(bitstoreal(realtobits(-1.5)) = -1.5);
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- NaN classes, both zeros, signed infinities and continuation after division by zero. -/
vhdl exceptions where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable z : float32 := zerofp(8,23);
      variable i : float32 := pos_inffp(z);
      variable q : float32 := qnanfp(z);
      variable n : float32 := nanfp(z);
      variable one : float32 := to_float(1,z);
    begin
      report to_hstring(n);
      report to_hstring(q);
      report to_hstring(i);
      report to_hstring(z);
      report to_hstring(-z);
      report to_hstring(i-i);
      report to_hstring(z*i);
      report to_hstring(z/z);
      report to_hstring(one/z);
      report to_hstring(one/(-z));
      report to_hstring(sqrt(-one));
      report to_hstring(nextafter(z,-one));
      report to_hstring(nextafter(-z,one));
      report to_hstring(abs(-one));
      report to_hstring(copysign(one,-one));
      report to_hstring(reciprocal(-z));
      report to_hstring(n+one);
      report to_hstring(q*one);
      report to_hstring(dividebyp2(one,one));
      report boolean'image(q /= q);
      report boolean'image(unordered(n,one));
      report boolean'image(finite(i));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- COPYSIGN yields an ascending concatenation until a constrained assignment reindexes it. -/
vhdl copy where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable x : float32 := to_float(1,8,23);
      variable y : float32;
      procedure inspect(v : float) is
      begin
        report integer'image(v'left);
        report integer'image(v'right);
        report boolean'image(v'ascending);
      end procedure;
    begin
      inspect(copysign(x,-x));
      report to_hstring(copysign(x,-x));
      report to_hstring(to_slv(copysign(x,-x)));
      y := copysign(x,-x);
      report to_hstring(y);
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Distinguish a widened REAL from a quotient computed at binary128 precision. -/
vhdl realBoundary where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
    begin
      report to_hstring(to_float(1.0 / 3.0, 15, 112));
      report to_hstring(to_float(1, 15, 112) / to_float(3, 15, 112));
      report to_hstring(to_float(0.000007, 15, 112));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Exercise the error paths with and without GOOD. The process must
continue after each report and keep the result width and LINE suffix. -/
vhdl recovery where
  library ieee; use ieee.std_logic_1164.all; use ieee.float_pkg.all;
  use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable t : float(3 downto -3) := "1100000";
      variable bad : float(3 downto 0);
      variable a, b : float(3 downto -4);
      variable x : float32;
      variable l : line;
      variable ok : boolean;
    begin
      a := "0000-00L";
      b := "0U00100H";
      assert (a ?/= b) = '1';
      assert (b ?= a) = '0';
      b := "0U00100L";
      assert (a ?= b) = 'U';
      b := "0Z00100L";
      assert (a ?/= b) = 'X';
      bad := t + "00000000";
      report to_string(bad);
      bad := "00000000" * t;
      report to_string(bad);
      l := new string'("0_24.34567_00");
      oread(l, x);
      deallocate(l);
      l := new string'("4_24345.67_000");
      oread(l, x);
      deallocate(l);
      l := new string'("4:_24345.67_000");
      oread(l, x);
      deallocate(l);
      l := new string'("1:24345:67_000");
      oread(l, x, ok);
      assert not ok;
      report l.all;
      deallocate(l);
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Expected report payloads before each completion marker. -/
def cases : List (String × VHDLFrontEnd.CST.Tree × List String) :=
  [("base", base, ["0:01111111:10000000000000000000000", "BE800000", "3FA00000", "3FE00000",
      "BEC00000", "C0C00000", "00000000", "00000000", "3F9CC471", "3F900000", "3F2AAAAB",
      "40C00000", "2", "pos_normal"]),
   ("recovery", recovery, ["X:XXX:", "X:XXX:", "67_000"]),
   ("parts", parts, ["111000000000000000000000", "-1", "1", "BFE00000",
      "1.11000000000000000000000", "BFE00000", "110.010", "BFE00000"]),
   ("io", io, ["0:01111111:11000000000000000000000", "true", "3FE00000", "3FE00000", "true",
      "0:01111111:11000000000000000000000", "07770000000", "true", "3FE00000",
      "0:01111111:00000000000000000000000", "3F800000"]),
   ("custom", custom, ["0:0111:11110", "0C9", "0:0111:11111", "1:0111:11111"]),
   ("wide", wide, ["3FFF0000000000000000000000000001", "40008000000000000000000000000000",
      "40010000000000000000000000000000", "BFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF",
      "40008000000000000000000000000002", "3FFD5555555555555555555555555557",
      "3FFF0000000000000000000000000000", "40000000000000000000000000000001",
      "3F800000", "3FF0000000000000", "3FFF0000000000000000000000000000", "BFF8000000000000", "true"]),
   ("exceptions", exceptions, ["7FC00000", "7F800001", "7F800000", "00000000", "80000000",
      "7F800001", "7F800001", "7F800001", "7F800000", "FF800000", "7F800001",
      "80000001", "00000001", "3F800000", "000001FD", "7F800000", "7F800001", "7F800001",
      "3F800000", "true", "true", "true"]),
   ("copy", copy, ["-2147483648", "-2147483617", "true", "000001FD", "BF800000", "BF800000"]),
   ("realBoundary", realBoundary, ["3FFD5555555555555000000000000000",
      "3FFD5555555555555555555555555555", "3FEDD5C31593E5FB7000000000000000"]),
   ("precision", Examples.FloatingPrecision.source, [])]

/-- Run native checks without any dependency on GHDL or its source tree. -/
def run : IO Unit := do
  ensure ((← IO.ofExcept Semantic.Floating.checkBodies) == 231) "floating-point interface changed"
  checkFinite
  for (name, source, expected) in cases do
    let trace ← IO.ofExcept (LeanVHDL.trace source)
    let notes := trace.messages.toList.filterMap fun m =>
      if m.severity == .note then some m.text else none
    ensure (notes == expected ++ ["completed"]) s!"{name} unexpected reports {notes}"
    let errors := if name == "exceptions" then 3 else if name == "recovery" then 5 else 0
    if name == "recovery" then
      let reports := (trace.messages.filter (·.severity == .error)).toList.map (·.text)
      let packageName := ":ieee:float_generic_pkg:"
      let unbounded := packageName ++ " Unbounded number passed, was a literal used?"
      ensure (reports == [unbounded, unbounded,
        packageName ++ "OREAD: short string encounted: 0_24.34567_00 needs to have 11 valid octal characters.",
        packageName ++ "OREAD: error encounted reading STRING 67_000",
        packageName ++ "OREAD: Illegal sign bit STRING encounted "]) "incorrect floating-point diagnostics"
    ensure ((trace.messages.filter (·.severity == .error)).size == errors &&
      trace.messages.size == notes.length + errors) s!"{name} unexpected diagnostics"
    if name == "precision" then
      let view ← IO.ofExcept (Widgets.Waveform.ofTrace trace (some "bench.single_result"))
      let [row] := view.rows.toList | throw (IO.userError "missing floating-point waveform")
      let some range := row.vectorRange | throw (IO.userError "missing floating-point bounds")
      ensure (range.left == 8 && range.right == -23 && !row.binary &&
        (← IO.ofExcept trace.toVcd).contains "double_result[11:-52]") "floating-point range lost"
  IO.println s!"Floating point passed 37,632 independent checks and {cases.length} VHDL benches."

end LeanVHDLTest.FloatingTests
