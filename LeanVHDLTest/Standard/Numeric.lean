/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Arithmetic.MultiplyAccumulate

/-!
# IEEE.NUMERIC_STD package and simulation tests

The benches exercise overload selection, signed and unsigned result widths,
range inference, nine-valued operands, TEXTIO and failure diagnostics. An
independent four-bit model checks the records produced by VHDL for all
256 ordered input pairs, including every nonzero divisor.
-/

namespace LeanVHDLTest.StandardNumeric

open LeanVHDL LeanVHDL.ResolvedCore

/-- Identify a failed invariant in both editor and headless test runs. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- All four-bit operands, interpreted both unsigned and in two's complement. -/
vhdl pairs where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable row : line;
      variable a, b : unsigned(3 downto 0);
      variable x, y : signed(3 downto 0);
    begin
      for i in 0 to 15 loop
        a := to_unsigned(i, 4);
        x := signed(a);
        for j in 0 to 15 loop
          b := to_unsigned(j, 4);
          y := signed(b);
          write(row, a + b);
          write(row, a - b);
          write(row, a * b);
          write(row, x * y);
          write(row, a < b);
          write(row, x < y);
          if j /= 0 then
            write(row, a / b);
            write(row, a rem b);
            write(row, x / y);
            write(row, x rem y);
            write(row, x mod y);
          end if;
          writeline(output, row);
        end loop;
        wait for 1 ns;
      end loop;
      wait;
    end process;
  end architecture;
end vhdl

/-- Encode an independent expected value using the decimal integer's binary digits. -/
private def binary (width : Nat) (value : Int) : String :=
  let digits := Nat.toDigits 2 (value % (2 ^ width : Int)).toNat
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

/-- Reinterpret the high bit of a four-bit nonnegative integer as a sign bit. -/
private def signed (n : Int) : Int := if n < 8 then n else n - 16

/-- The quotient truncates towards zero. REM follows the dividend and
MOD follows the divisor, including when exactly one operand is negative. -/
private def expected (a b : Int) : String :=
  let x := signed a
  let y := signed b
  let row := binary 4 (a+b) ++ binary 4 (a-b) ++ binary 8 (a*b) ++ binary 8 (x*y) ++
    toString (decide (a < b)) ++ toString (decide (x < y))
  if b == 0 then row else
    let quotient := (if (x < 0) == (y < 0) then 1 else -1) * Int.ofNat (x.natAbs / y.natAbs)
    let modulo := if y < 0 then -((-x) % (-y)) else x % y
    row ++ binary 4 (a/b) ++ binary 4 (a%b) ++ binary 4 quotient ++
      binary 4 (x - quotient * y) ++ binary 4 modulo

/-- Check each record in input order so the first failure names both operands. -/
def checkPairs (source : VHDLFrontEnd.CST.Tree) : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace source)
  ensure (!trace.hasErrors && trace.outputLines.size == 256 && trace.timeFs == 16000000)
    "incomplete four-bit arithmetic trace"
  for a in [:16] do
    for b in [:16] do
      let want := expected a b
      let got := trace.outputLines[16 * a + b]!
      ensure (got == want) s!"numeric pair {a}, {b} expected {want}, got {got}"

/-- Exercise both directions, mixed widths, scalar operands, casts and vector-sized conversions. -/
vhdl mixed where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a : unsigned(3 downto 0) := to_unsigned(14, 4);
    signal b : unsigned(2 to 4) := "011";
    signal x : signed(3 downto 0) := to_signed(-7, 4);
    signal y : signed(2 downto 0) := "011";
    signal sum : unsigned(4 downto 0);
    signal product : signed(6 downto 0);
    signal bits : std_logic_vector(3 downto 0);
  begin
    sum <= resize(a, sum'length) + b;
    product <= x * y;
    bits <= std_logic_vector(x);

    process
    begin
      wait for 1 ns;
      report to_string(sum);
      report to_string(product);
      report to_string(bits);
      report to_string(a + b);
      report to_string(a - b);
      report to_string(x / y);
      report to_string(x rem y);
      report to_string(x mod y);
      assert to_integer(sum) = 17;
      assert to_integer(product) = -21;
      assert to_integer(signed(bits)) = -7;
      assert to_integer(unsigned(bits)) = 9;
      assert x < y and 0 > x;
      assert a > b and a < 20;
      assert resize(y, x) = 3;
      assert resize(x, 3) = -3;
      assert to_signed(3, x) = y;
      assert to_unsigned(3, a) = b;
      assert shift_right(x, 2) = -2;
      assert (x srl 2) = 2;
      assert (x sla -1) = -4;
      assert (x sra 1) = -4;
      assert (b rol -1) = 5;
      assert rotate_right(b, 5) = 6;
      assert rotate_left(b, 6) = b;
      assert minimum(x, y) = x;
      assert maximum(a, b) = a;
      assert abs x = 7;
      assert -x = 7;
      assert 4 - x = -5;
      assert to_integer(x * 3) = -21;
      assert to_integer(2 * a) = 28;
      assert to_integer(14 / b) = 4;
      assert to_integer((-7) mod y) = 2;
      assert x + '1' = -6;
      assert '0' - a = 2;
      assert find_leftmost(b, '1') = 3;
      assert find_rightmost(b, '1') = 4;
      assert std_match(a, "11--");
      assert (b ?= 3) = '1';
      assert (a ?> b) = '1';
      assert (x ?< y) = '1';
      assert (x and '0') = 0;
      assert (or b) = '1';
      assert to_hstring(x) = "9";
      assert to_ostring(x) = "71";
      assert to_hex_string(a) = "E";
      assert not is_x(x);
      wait;
    end process;
  end architecture;
end vhdl

/-- Open constants acquire their ranges from the selected numeric functions. -/
vhdl constants where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant a : signed := to_signed(-7, 4);
    constant b : signed := a * 2;
    signal z : signed(5 downto 0) := resize(a, 6);
  begin
    process
    begin
      assert a'length = 4;
      assert b'left = 7;
      assert b'right = 0;
      assert not b'ascending;
      assert b = -14;
      assert z = -7;
      wait;
    end process;
  end architecture;
end vhdl

/-- Signed hexadecimal padding must agree with the first retained bit.
Nulls, unknowns and explicit truncations exercise the warning path. -/
vhdl streams where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable row, result : line;
      variable good : boolean;
      variable a : signed(4 downto 0);
      variable b : unsigned(4 downto 0);
      variable x : signed(3 downto 0) := "LLHH";
      variable bad : unsigned(3 downto 0) := "0X10";
      variable empty : signed(1 to 0);
    begin
      readline(input, row);
      hread(row, a, good);
      assert good and a = -3;
      hwrite(result, a);
      owrite(result, a);
      bread(row, b, good);
      assert good and b = 21;
      bwrite(result, b);
      hread(row, a, good);
      assert not good;
      writeline(output, result);
      assert to_integer(x) = 3;
      assert to_string(bad + 1) = "XXXX";
      assert to_string(bad * b) = "XXXXXXXXX";
      assert to_string(to_01(bad, '1')) = "1111";
      assert to_string(resize(empty, 3)) = "000";
      assert to_string(resize(x, 6)) = "LLLLHH";
      assert to_string(resize(to_signed(7, 4), 3)) = "011";
      assert to_integer(bad) = 0;
      assert to_integer(empty) = 0;
      assert to_integer(to_signed(7, 3)) = -1;
      assert to_integer(to_unsigned(16, 4)) = 0;
      wait;
    end process;
  end architecture;
end vhdl

/-- Cross the host word boundary and exercise the extreme INTEGER values,
named associations, unresolved subtypes and a resolved numeric bus. -/
vhdl wide where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal wide : unsigned(79 downto 0) := (others => '1');
    signal resolved_bus : signed(1 downto 0);
    signal state : u_signed(2 downto 0) := "100";
    signal first : unsigned(5 to 8) := "0110";
  begin
    resolved_bus <= "Z1";
    resolved_bus <= "00";

    process
      variable delta : signed(3 downto 0);
      variable n : integer := -5;
    begin
      wait for 1 ns;
      assert to_string(resolved_bus) = "0X";
      assert wide + 1 = 0;
      assert (wide * wide) srl 80 = wide - 1;
      assert state = -4;
      assert -state = state;
      assert abs state = state;
      assert to_integer(shift_right(state, 30)) = -1;
      assert to_integer(to_signed(-2147483648, 32)) = -2147483648;
      assert to_integer(to_unsigned(2147483647, 32)) = 2147483647;
      assert find_leftmost(first, '1') = 6;
      assert find_rightmost(first, '1') = 7;
      delta := to_signed(size => 4, arg => n);
      assert delta + 5 = 0;
      wait;
    end process;
  end architecture;
end vhdl

/-- All four calls supply the same ARG and SIZE. Only the last call
uses reordered named associations with two static arguments. -/
vhdl namedOrder where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable n : integer := 6;
    begin
      report to_string(to_signed(6, 4));
      report to_string(to_signed(arg => 6, size => 4));
      report to_string(to_signed(size => 4, arg => n));
      report to_string(to_signed(size => 4, arg => 6));
      wait;
    end process;
  end architecture;
end vhdl

/-- A negative value makes a swapped argument observable as a range error. -/
vhdl negativeOrder where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
    begin
      report to_string(to_signed(size => 4, arg => -5));
      wait;
    end process;
  end architecture;
end vhdl

/-- Mixed signedness requires an explicit conversion. -/
vhdl mixedTypes where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal x : signed(3 downto 0) := "0001";
    signal y : unsigned(3 downto 0) := "0000";
    signal z : unsigned(3 downto 0);
  begin
    z <= x + y;
  end architecture;
end vhdl

/-- DIVMOD returns X after reporting an error when the severity policy
allows execution to continue. Test vector and integer divisors. -/
vhdl zeroDivisor where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal x : signed(3 downto 0) := "0001";
    signal y : unsigned(3 downto 0) := "0000";
    signal z : unsigned(3 downto 0);
  begin
    z <= unsigned(x) / y;

    process
    begin
      wait for 1 ns;
      report to_string(z);
      report to_string(unsigned(x) rem 0);
      report to_string(unsigned(x) mod y);
      wait;
    end process;
  end architecture;
end vhdl

/-- Verify nominal identity and source provenance in reverse dependency order. -/
private def checkPackage : IO Unit := do
  let index ← IO.ofExcept ((indexFiles [{name := "mixed", tree := mixed}]).mapError reprStr)
  let some pkg := index.numericPackage? | throw (IO.userError "missing NUMERIC_STD declaration")
  ensure (index.sources.size == 7 && index.sources[0]!.tree == mixed &&
    index.sources[6]!.tree == Standard.IEEE.numericStdBody && !index.externalPackages.contains pkg)
    "incorrect numeric dependency set"
  let reversed ← IO.ofExcept ((indexStandardFiles index.sources.toList.reverse).mapError reprStr)
  let lib ← IO.ofExcept ((Semantic.analyzeIndex reversed).mapError reprStr)
  let some scope := lib.numericScope | throw (IO.userError "unlinked NUMERIC_STD body")
  for type in [Semantic.Builtin.unsigned, Semantic.Builtin.signed] do
    let some id := lib.types[type.index]!.declaration
      | throw (IO.userError "numeric type lacks a source declaration")
    let decl := lib.names.declarations[id.index]!
    ensure (decl.scope == scope && decl.origin.span.isSome && decl.origin.source == 1)
      "wrong numeric declaration scope or span"
  let count ← IO.ofExcept (Semantic.Numeric.checkBodies Standard.IEEE.numericStd Standard.IEEE.numericStdBody)
  ensure (count == 250) "unexpected number of public NUMERIC_STD subprograms"

/-- Exercise the ordinary simulator, including the example used in Infoview. -/
def run : IO Unit := do
  checkPackage
  checkPairs pairs
  let tests ← IO.ofExcept (LeanVHDL.trace mixed)
  ensure (!tests.hasErrors && tests.messages.map (·.text) ==
    #["10001", "1101011", "1001", "0001", "1011", "1110", "111", "010"])
    s!"mixed widths and conversions failed {repr (tests.messages.map (·.text))}"
  let extremes ← IO.ofExcept (LeanVHDL.trace wide)
  ensure (!extremes.hasErrors) "wide arithmetic or named associations failed"
  let named ← IO.ofExcept (LeanVHDL.trace namedOrder)
  ensure (!named.hasErrors && named.messages.map (·.text) == Array.replicate 4 "0110")
    "TO_SIGNED ignored named argument order"
  let negative ← IO.ofExcept (LeanVHDL.trace negativeOrder)
  ensure (!negative.hasErrors && negative.messages.map (·.text) == #["1011"])
    "TO_SIGNED treated a negative value as a length"
  let bounds ← IO.ofExcept (LeanVHDL.trace constants)
  ensure (!bounds.hasErrors) "numeric constants lost their bounds"
  let io ← IO.ofExcept (LeanVHDL.trace streams (limits := {inputLines := ["FD 10101 1D"]}))
  ensure (!io.hasErrors && io.outputLines == #["FD7510101"] &&
      io.messages.all (fun m => m.severity == .warning && m.kind == .assertion) &&
      io.messages.map (·.text) == #["NUMERIC_STD.TO_INTEGER: metavalue detected, returning 0",
        "NUMERIC_STD.TO_INTEGER: null detected, returning 0",
        "NUMERIC_STD.TO_SIGNED: vector truncated", "NUMERIC_STD.TO_UNSIGNED: vector truncated"])
    s!"incorrect numeric fields or warnings {repr (io.messages.map (·.text))}"
  let mac ← IO.ofExcept (LeanVHDL.trace Examples.MultiplyAccumulate.source)
  ensure (!mac.hasErrors && mac.messages.map (·.text) == #["Total = 18", "Total = -2", "Total = -16"])
    "multiply-accumulate example failed"
  let dump ← IO.ofExcept mac.toVcd
  ensure (dump.contains "total" && dump.contains "1111110000") "signed signal missing in VCD"
  let .error [bad] := Simulation.runFiles [{name := "mixedTypes", tree := mixedTypes}] {entity := "bench"}
    | throw (IO.userError "implicit signed/unsigned mixing was accepted")
  ensure (bad.code == .typeMismatch) s!"unexpected mixed-type failure {repr bad}"
  let zero ← IO.ofExcept (LeanVHDL.trace zeroDivisor)
  let errors := zero.messages.filter (·.severity == .error)
  ensure (zero.hasErrors && errors.size == 3 && errors.all (fun m =>
    m.kind == .assertion && m.text == "NUMERIC_STD.DIVMOD: DIV, MOD, or REM by zero") &&
    (zero.messages.filter (·.severity == .note)).map (·.text) == Array.replicate 3 "XXXX")
    s!"unexpected division diagnostics {repr (zero.messages.map (·.text))}"
  let stopped ← IO.ofExcept (LeanVHDL.trace zeroDivisor (limits := {stopSeverity := some .error}))
  ensure (stopped.completion == .severityLimit && stopped.timeFs == 0 && stopped.messages.size == 1)
    "division assertion did not stop at the severity threshold"
  IO.println "NUMERIC_STD passed 256 operand pairs, widths, conversions, streams and diagnostics."

end LeanVHDLTest.StandardNumeric
