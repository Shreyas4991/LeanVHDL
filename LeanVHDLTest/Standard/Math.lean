/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Arithmetic.Quadrature

/-!
# Real and complex arithmetic regressions

The benches check identities, exact axis values, principal angles,
overload selection and domain diagnostics. A separate modular recurrence
checks UNIFORM independently of the quotient-based procedure body.
-/

namespace LeanVHDLTest.MathTests

open LeanVHDL LeanVHDL.ResolvedCore

/-- Exercise both exponent profiles, both arctangents and persistent seeds. -/
vhdl realBench where
  library ieee; use ieee.math_real.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant third : real := 1.0 / 3.0;
    constant large : real := 9007199254740992.0;
    constant folded : real := (large + 1.0) - large;
    constant width : integer := integer(ceil(log2(17.0)));
    signal sample : bit_vector(width - 1 downto 0) := (others => '0');
  begin
    process
      variable a, b : positive := 1;
      variable x : real;
    begin
      assert sample'length = 5 severity failure;
      x := large;
      assert folded = 0.0 and (x + 1.0) - x = folded severity failure;
      assert (x + 3.0) - x = 4.0 severity failure;
      x := 0.1;
      assert x + 0.2 > 0.3 severity failure;
      assert (third - third * 2.0**(-45)) = 0.3333333333333238 severity failure;
      assert sign(-2.0) = -1.0 and trunc(-1.9) = -1.0 severity failure;
      assert floor(-1.1) = -2.0 and ceil(-1.1) = -1.0 severity failure;
      assert round(-2.5) = -3.0 and round(2.5) = 3.0 severity failure;
      assert (-5.25) mod 2.0 = 0.75 and 5.25 mod (-2.0) = -0.75 severity failure;
      assert realmax(-1.0, 3.0) = 3.0 and realmin(-1.0, 3.0) = -1.0 severity failure;
      assert abs(sqrt(2.0) - math_sqrt_2) < 1.0e-12 severity failure;
      assert abs(cbrt(-27.0) + 3.0) < 1.0e-12 severity failure;
      assert abs(9 ** 0.5 - 3.0) < 1.0e-12 severity failure;
      assert abs(16.0 ** 0.25 - 2.0) < 1.0e-12 severity failure;
      assert abs(log(exp(2.0)) - 2.0) < 1.0e-12 severity failure;
      assert abs(log(base => 3.0, x => 27.0) - 3.0) < 1.0e-12 severity failure;
      assert abs(log10(100.0) - 2.0) < 1.0e-12 severity failure;
      assert sin(math_pi) = 0.0 and cos(math_pi_over_2) = 0.0 severity failure;
      assert abs(tan(math_pi_over_4) - 1.0) < 1.0e-7 severity failure;
      assert abs(arcsin(0.5) - math_pi/6.0) < 1.0e-7 severity failure;
      assert abs(arccos(0.5) - math_pi_over_3) < 1.0e-7 severity failure;
      assert abs(arctan(1.0) - math_pi_over_4) < 1.0e-7 severity failure;
      assert abs(arctan(x => -1.0, y => 1.0) - 3.0*math_pi_over_4) < 1.0e-7 severity failure;
      assert abs(arcsinh(sinh(-0.5)) + 0.5) < 1.0e-12 severity failure;
      assert abs(arccosh(cosh(0.5)) - 0.5) < 1.0e-12 severity failure;
      assert abs(arctanh(tanh(0.5)) - 0.5) < 1.0e-12 severity failure;
      uniform(seed2 => b, x => x, seed1 => a);
      assert a = 40014 and b = 40692 and abs(x - 0.999999671491189) < 1.0e-12 severity failure;
      for i in 1 to 100 loop
        uniform(a, b, x);
        assert 0.0 < x and x < 1.0 severity failure;
        report integer'image(a) & " " & integer'image(b) & " " & integer'image(integer(x*1.0e8));
      end loop;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Check record-valued constants, complex identities and polar equality. -/
vhdl complexBench where
  library ieee; use ieee.math_real.all; use ieee.math_complex.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant z : complex := cmplx(3.0, 4.0);
    constant root : complex := sqrt(z);
    constant p : complex_polar := complex_to_polar(z);
  begin
    process
      variable zero, other : complex_polar;
      variable w : complex;
    begin
      assert abs(z) = 5.0 and abs(p) = 5.0 severity failure;
      assert abs(root - cmplx(2.0, 1.0)) < 1.0e-7 severity failure;
      assert abs(polar_to_complex(p) - z) < 1.0e-7 severity failure;
      assert abs(exp(log(z)) - z) < 1.0e-7 severity failure;
      assert abs(sin(z)*sin(z) + cos(z)*cos(z) - 1.0) < 1.0e-6 severity failure;
      assert get_principal_value(-math_pi) = math_pi severity failure;
      assert get_principal_value(3.0*math_pi) = math_pi severity failure;
      assert arg(cmplx(-2.0)) = math_pi severity failure;
      zero := (0.0, 0.0);
      other := (0.0, 1.0);
      assert zero = other and not (zero /= other) severity failure;
      assert ieee.math_complex."="(zero, other) severity failure;
      w := (z * conj(z)) / 5.0;
      assert w = cmplx(5.0) severity failure;
      assert math_cbase_j * math_cbase_j = -math_cbase_1 severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Require the specified continuation values after twelve domain errors. -/
vhdl domains where
  library ieee; use ieee.math_real.all; use ieee.math_complex.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable x : real;
      variable z : complex;
      variable a : positive := 2147483563;
      variable b : positive := 1;
    begin
      x := sqrt(-1.0); assert x = 0.0 severity failure;
      x := log(0.0); assert x = real'low severity failure;
      x := arcsin(2.0); assert x = 2.0 severity failure;
      x := arccos(-2.0); assert x = -2.0 severity failure;
      x := arctan(0.0, 0.0); assert x = 0.0 severity failure;
      x := arccosh(0.5); assert x = 0.5 severity failure;
      x := arctanh(1.0); assert x = 1.0 severity failure;
      x := 3.0 mod 0.0; assert x = 0.0 severity failure;
      x := (-2) ** 2.0; assert x = 0.0 severity failure;
      x := 0.0 ** 0.0; assert x = 0.0 severity failure;
      uniform(a, b, x);
      assert x = 0.0 and b = 1 and a = 2147483563 severity failure;
      z := polar_to_complex((2.0, -math_pi));
      assert z = math_czero severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Read an allocated LINE and reuse it after deallocation. -/
vhdl lines where
  library ieee; use ieee.float_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable row : line;
      variable data : float32;
      variable good : boolean;
    begin
      row := new string'("0:01111111:00000000000000000000000");
      read(row, data);
      assert classfp(data) = pos_normal severity failure;
      deallocate(row);
      assert row = null severity failure;
      deallocate(row);
      write(row, data);
      assert row.all = "0:01111111:00000000000000000000000" severity failure;
      deallocate(row);
      row := new string'("157.4de_f00 1:57:4de_f00");
      for i in 1 to 2 loop
        hread(row, data, good);
        assert good and to_hstring(data) = "ABA6F780" severity failure;
      end loop;
      deallocate(row);
      row := new string'("0:024:34567_000");
      oread(row, data, good);
      assert good and to_hstring(data) = "0A397700" severity failure;
      deallocate(row);
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- At the upper exponential boundary, the declaration defines a domain error. -/
vhdl overflow where
  library ieee; use ieee.math_real.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable x : real;
    begin
      assert exp(-710.0) = 0.0 severity failure;
      x := exp(710.0);
      assert x = real'high severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Recompute seeds by modular multiplication and scale by the exact decimal factor. -/
private def samples : List String := Id.run do
  let mut a := 40014
  let mut b := 40692
  let mut rows := []
  for _ in [:100] do
    a := a * 40014 % 2147483563
    b := b * 40692 % 2147483399
    let z := if a > b then a - b else a + 2147483562 - b
    let scaled := (z * 4656613 + 50000000) / 100000000
    rows := s!"{a} {b} {scaled}" :: rows
  return rows.reverse

/-- Each case has a precise sequence of reports and a count of deliberate errors. -/
def cases : List (String × VHDLFrontEnd.CST.Tree × List String × Nat) :=
  [("elementary", realBench, samples, 0), ("complex", complexBench, [], 0),
   ("domains", domains, [], 12), ("line", lines, [], 0),
   ("quadrature", Examples.Quadrature.source, ["100 0", "71 71", "0 100", "-71 71", "-100 0",
      "-71 -71", "0 -100", "71 -71", "100 0"], 0)]

/-- Exercise the finite binary64 endpoints with exact powers of two.
The last tie overflows when rounding increments the largest significand. -/
private def checkBinary64 : IO Unit := do
  let quantum : Rat := 1 / 2^1074
  let maximum : Rat := 2^1024 - 2^971
  for sign in [(-1 : Rat), 1] do
    for (x, expected) in [(quantum / 2, 0), (quantum, quantum),
        (3 * quantum / 2, 2 * quantum), (1 + 1 / 2^53, 1),
        (1 + 3 / 2^53, 1 + 1 / 2^51), (maximum, maximum)] do
      let observed ← IO.ofExcept (Semantic.Binary64.quantize (sign * x))
      unless observed == sign * expected do throw (IO.userError "incorrect binary64 rounding")
    if (Semantic.Binary64.quantize (sign * (maximum + 2^970))).isOk then
      throw (IO.userError "binary64 rounding missed overflow")

/-- Check the declared package interface and every simulated report without GHDL. -/
def run : IO Unit := do
  checkBinary64
  unless (← IO.ofExcept Semantic.MathReal.checkBodies) == 31 do
    throw (IO.userError "unexpected MATH_REAL interface")
  for (name, source, expected, errors) in cases do
    let trace ← IO.ofExcept (LeanVHDL.trace source)
    let notes := trace.messages.toList.filterMap fun m =>
      if m.severity == .note then some m.text else none
    unless notes == expected ++ ["completed"] &&
        (trace.messages.filter (·.severity == .error)).size == errors &&
        trace.messages.size == notes.length + errors do
      throw (IO.userError s!"{name} unexpected math results or diagnostics {notes.take 3}")
  let trace ← IO.ofExcept (LeanVHDL.trace overflow)
  let [issue, done] := trace.messages.toList | throw (IO.userError "missing EXP diagnostic")
  unless issue.kind == .assertion && issue.severity == .error &&
      issue.text == "X > LOG(REAL'HIGH) in EXP(X)" && done.text == "completed" do
    throw (IO.userError "wrong EXP overflow behavior")
  IO.println "Real and complex math passed 6 benches, including 100 independent UNIFORM samples."

end LeanVHDLTest.MathTests
