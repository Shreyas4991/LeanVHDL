/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.NumericMessages
import LeanVHDLTest.Standard.Floating

/-!
# Comparing IEEE floating-point operations with GHDL

The minimum package format has one sign bit, three exponent bits and
three fraction bits. Its full Cartesian product includes both signs of
zero, every subnormal and all NaN payloads. Extra runs cover explicit
rounding controls and the much wider range of binary32 exponents.
-/

namespace LeanVHDLTest.Differential.FloatingPoint

/-- Check 11 fields per pair. The report time and row identify both encodings. -/
private def binary : String :=
  "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable a, b : float(3 downto -3);
  begin
    for i in 0 to 127 loop
      a := to_float(std_logic_vector(to_unsigned(i, 7)), 3, 3);
      for j in 0 to 127 loop
        b := to_float(std_logic_vector(to_unsigned(j, 7)), 3, 3);
        report to_hstring(a+b) & \"|\" &
          to_hstring(a-b) & \"|\" &
          to_hstring(a*b) & \"|\" &
          to_hstring(a/b) & \"|\" &
          to_hstring(a rem b) & \"|\" &
          to_hstring(a mod b) & \"|\" &
          to_hstring(nextafter(a,b)) & \"|\" &
          to_hstring(minimum(a,b)) & \"|\" &
          to_hstring(maximum(a,b)) & \"|\" &
          boolean'image(a=b) & \"|\" &
          boolean'image(a<b);
      end loop;
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Check unary operations, classification, resizing and conversion on all encodings. -/
private def unary : String :=
  "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable a : float(3 downto -3);
  begin
    for i in 0 to 127 loop
      a := to_float(std_logic_vector(to_unsigned(i, 7)), 3, 3);
      report to_hstring(-a) & \"|\" &
        to_hstring(abs a) & \"|\" &
        to_hstring(sqrt(a)) & \"|\" &
        to_hstring(reciprocal(a)) & \"|\" &
        to_hstring(scalb(a,1)) & \"|\" &
        to_hstring(scalb(a,-1)) & \"|\" &
        to_hstring(resize(a,4,5)) & \"|\" &
        to_hstring(to_float32(a)) & \"|\" &
        to_hstring(to_signed(a,6)) & \"|\" &
        to_hstring(to_unsigned(a,6)) & \"|\" &
        valid_fpstate'image(classfp(a)) & \"|\" &
        boolean'image(finite(a)) & \"|\" &
        integer'image(logb(a)) & \"|\" &
        integer'image(to_integer(a));
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Compare every rounding direction on both sides of zero in increments of 1/64. -/
private def conversions : String :=
  "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable x : real;
  begin
    for i in -160 to 160 loop
      x := real(i) / 64.0;
      report to_hstring(to_float(x,3,3,round_nearest)) & \"|\" &
        to_hstring(to_float(x,3,3,round_inf)) & \"|\" &
        to_hstring(to_float(x,3,3,round_neginf)) & \"|\" &
        to_hstring(to_float(x,3,3,round_zero));
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Exercise explicit zero guards, directed rounding and cancellation in MAC. -/
private def policies : String :=
  "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable a, b : float(3 downto -3);
  begin
    for i in 0 to 127 loop
      a := to_float(std_logic_vector(to_unsigned(i, 7)), 3, 3);
      for j in 0 to 9 loop
        b := to_float(std_logic_vector(to_unsigned(j * 13, 7)), 3, 3);
        report to_hstring(add(a,b,round_inf)) & \"|\" &
          to_hstring(add(a,b,round_zero)) & \"|\" &
          to_hstring(add(a,b,round_neginf)) & \"|\" &
          to_hstring(multiply(a,b,round_inf)) & \"|\" &
          to_hstring(multiply(a,b,round_zero)) & \"|\" &
          to_hstring(divide(a,b,round_inf)) & \"|\" &
          to_hstring(divide(a,b,round_neginf)) & \"|\" &
          to_hstring(add(a,b,round_nearest,0)) & \"|\" &
          to_hstring(multiply(a,b,round_nearest,0)) & \"|\" &
          to_hstring(mac(a,b,a)) & \"|\" &
          to_hstring(mac(a,b,-b));
      end loop;
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Compare binary32 arithmetic with widely separated exponents and subnormal inputs. -/
private def singlePrecision : String :=
  "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable a, b : float32;
  begin
    for i in 0 to 255 loop
      a := to_float(std_logic_vector(to_unsigned(8388607 * i, 32)), 8, 23);
      for j in 1 to 7 loop
        b := to_float(std_logic_vector(to_unsigned(151487267 * j, 32)), 8, 23);
        report to_hstring(a+b) & \"|\" &
          to_hstring(a-b) & \"|\" &
          to_hstring(a*b) & \"|\" &
          to_hstring(a/b) & \"|\" &
          to_hstring(a rem b) & \"|\" &
          to_hstring(a mod b) & \"|\" &
          to_hstring(sqrt(a)) & \"|\" &
          to_hstring(mac(a,b,a)) & \"|\" &
          to_hstring(mac(a,b,-b)) & \"|\" &
          to_hstring(reciprocal(a));
      end loop;
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Check each logic level in the leading fraction position. -/
private def logic : String :=
  "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable states : std_ulogic_vector(0 to 8) := \"UX01ZWLH-\";
    variable a : float(3 downto -3) := \"0011001\";
    variable b : float(3 downto -3) := \"0011101\";
  begin
    for i in 0 to 8 loop
      a(-1) := states(i);
      report to_string(a) & \"|\" &
        to_string(a+b) & \"|\" &
        to_string(a*b) & \"|\" &
        to_string(a/b) & \"|\" &
        to_string(a xor b) & \"|\" &
        to_string(to_01(a)) & \"|\" &
        to_string(to_x01(a)) & \"|\" &
        to_string(to_x01z(a)) & \"|\" &
        to_string(to_ux01(a)) & \"|\" &
        to_string(a ?= b) & \"|\" &
        to_string(a ?< b) & \"|\" &
        valid_fpstate'image(classfp(a)) & \"|\" &
        boolean'image(unordered(a,b)) & \"|\" &
        boolean'image(a=b) & \"|\" &
        boolean'image(std_match(a,b)) & \"|\" &
        to_hstring(a);
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Check both fixed-point types and short numeric conversions on every encoding. -/
private def fixed : String :=
  "library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
use ieee.fixed_float_types.all; use ieee.float_pkg.all; use std.textio.all; use ieee.fixed_pkg.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable a : float(3 downto -3);
  begin
    for i in 0 to 127 loop
      a := to_float(std_logic_vector(to_unsigned(i, 7)), 3, 3);
      report to_string(to_ufixed(a,1,-1)) & \"|\" &
        to_string(to_sfixed(a,1,-1)) & \"|\" &
        to_string(to_ufixed(a,2,-3)) & \"|\" &
        to_string(to_sfixed(a,2,-3)) & \"|\" &
        to_string(to_sfixed(a,1,-1,fixed_wrap,fixed_truncate)) & \"|\" &
        to_string(to_unsigned(a,3)) & \"|\" &
        to_string(to_signed(a,3));
      wait for 1 ns;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Require exact agreement on results, report times and diagnostics. -/
def run : IO Unit := do
  for (label, tree, expected) in FloatingTests.cases do
    checkNumericMessages "floating-point" label tree.source (expected.length + 1) (["exceptions", "recovery"].contains label)
  checkNumericMessages "floating-point" "logic" logic 10 true
  checkNumericMessages "floating-point" "numeric conversions" fixed 129 false
  checkNumericMessages "floating-point" "unary" unary 129 true
  checkNumericMessages "floating-point" "conversions" conversions 322 false
  checkNumericMessages "floating-point" "policies" policies 1281 true
  checkNumericMessages "floating-point" "binary32" singlePrecision 1793 true
  checkNumericMessages "floating-point" "all seven-bit pairs" binary 16385 true

end LeanVHDLTest.Differential.FloatingPoint
