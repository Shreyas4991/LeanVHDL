/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Arithmetic.FixedGain

/-!
# Fixed-point package regressions

The native tests check both the VHDL call boundary and the arithmetic.
An independent integer model counts eighths of a destination quantum
to check every guard-bit combination around positive and negative ties.
The simulation tests keep expected bit strings and binary points explicit.
-/

namespace LeanVHDLTest.FixedTests

open LeanVHDL LeanVHDL.ResolvedCore

/-- Fail immediately with the name of the affected operation. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Decode the low four bits independently, interpreting the top bit as
a negative weight only for signed results. -/
private def coefficient (bits : List Semantic.Value) (signed : Bool) : IO Int := do
  let mut raw := 0
  for b in bits do
    match b with
    | .enumeration 2 => raw := 2 * raw
    | .enumeration 3 => raw := 2 * raw + 1
    | _ => throw (IO.userError "unexpected nonbinary quantization result")
  return if signed && raw ≥ 8 then raw - 16 else raw

/-- Evaluate REAL conversion into 1 downto -2 using only integer arithmetic.
The input is n/32. The retained field and discarded eighths determine the tie. -/
private def checkRounding : IO Unit := do
  let mut count := 0
  for signed in [true, false], start in [144, 0] do
    for i in [:start+145] do
      let n := Int.ofNat i - start
      for guards in [:4] do
        let step := (2 : Int) ^ (3 - guards)
        let retained := n.tdiv step * step
        let low := retained / 8
        let tail := retained % 8
        for round in [true, false] do
          let increment := round && (tail > 4 || (tail == 4 && low % 2 == 1))
          let rounded := if increment then low + 1 else low
          for saturate in [true, false] do
            let expected := if saturate then
                if signed then max (-8) (min 7 rounded) else max 0 (min 15 rounded)
              else if signed then (rounded + 8) % 16 - 8 else rounded % 16
            let word := Semantic.Fixed.quantize signed ⟨1, -2⟩ (Rat.ofInt n / 32)
              {round, saturate, guards} true
            let actual ← coefficient word.bits signed
            ensure (actual == expected)
              s!"{n}/32 signed={signed} round={round} saturate={saturate} guards={guards} expected {expected}, got {actual}"
            count := count + 1
  ensure (count == 6944) "incomplete quantization sweep"

/-- Mixed-width arithmetic with signed inputs and a fractional product. -/
vhdl arithmetic where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.fixed_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal x : sfixed(3 downto -3) := to_sfixed(-2.5, 3, -3);
    signal y : sfixed(2 downto -2) := to_sfixed(1.25, 2, -2);
  begin
    process
    begin
      report to_string(x);
      report to_string(x + y);
      report to_string(x - y);
      report to_string(x * y);
      report to_string(x / y);
      report to_string(x rem y);
      report to_string(x mod y);
      report to_string(abs x);
      report to_string(resize(x, 2, 0));
      report to_string(to_signed(x, 6));
      report to_string(to_sfixed(0.6875, x));
      report to_hstring(x);
      assert to_integer(x) = -2 severity failure;
      assert to_real(x) = -2.5 severity failure;
      assert x < y severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Open constants retain the range of the function that produced them. -/
vhdl constants where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.fixed_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant a : ufixed := to_ufixed(2.375, 3, -3);
    constant b : ufixed := to_ufixed(1, 0, 0);
    constant c : ufixed := a * b;
    constant h : integer := ufixed_high(3, -3, '*', 0, 0);
    constant s : sfixed(sfix_high(6, 3) downto sfix_low(6, 3)) :=
      to_sfix(std_logic_vector'("0001000"), 7, 3);
  begin
    process
    begin
      assert s'length = 7 and s = 1 severity failure;
      assert ufix_high(7, 3) = s'high and ufix_low(7, 3) = s'low severity failure;
      assert sfix_high(6, 3, '*', 4, 1) = 7 severity failure;
      assert sfix_low(6, 3, '/', 4, 1) = -6 severity failure;
      assert c'high = h severity failure;
      assert c'low = -3 severity failure;
      report to_string(c);
      report to_string(a / b);
      report to_string(scalb(a, -2));
      report to_string(reciprocal(a));
      report to_string(a + 5);
      report to_string(a + 0.125);
      report to_string(a * 2);
      report to_string(ufixed'(from_hstring("2.6", 3, -3)));
      report to_string(to_ufixed(std_logic_vector'("1001"), 1, -2));
      report to_string(to_sfixed(c));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- A truncating instance with guard bits disabled can still override rounding per call. -/
vhdl policies where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    package fx is new ieee.fixed_generic_pkg
      generic map (fixed_round_style => fixed_truncate, fixed_overflow_style => fixed_wrap,
                   fixed_guard_bits => 0, no_warning => true);
    use fx.all;
    signal a : sfixed(2 downto -2) := to_sfixed(-1.75, 2, -2);
  begin
    process
    begin
      report to_string(resize(a, 2, 0));
      report to_string(to_sfixed(4.0, a));
      report to_string(a / 3);
      report to_string(to_sfixed(1.875, a));
      report to_string(to_sfixed(-1.875, a, fixed_saturate, fixed_round, 4));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Identically spelled nominal types and different policies in sibling instances. -/
vhdl instances where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    package narrow is new ieee.fixed_generic_pkg
      generic map (fixed_round_style => fixed_truncate, fixed_guard_bits => 0);
    package wide is new ieee.fixed_generic_pkg
      generic map (fixed_round_style => fixed_round, fixed_guard_bits => 6);
    signal a : narrow.sfixed(2 downto -3) := narrow.to_sfixed(1.75, 2, -3);
    signal b : wide.sfixed(2 downto -3) := wide.to_sfixed(1.75, 2, -3);
  begin
    process
    begin
      report narrow.to_string(narrow.resize(a, 2, 0));
      report wide.to_string(wide.resize(b, 2, 0));
      report narrow.to_string(narrow.divide(a, a));
      report wide.to_string(wide.divide(b, b));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Logic levels, signed shifts, rotations and fractional search indices. -/
vhdl logic where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.fixed_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a : sfixed(2 downto -2) := "11001";
    signal b : sfixed(2 downto -2) := "01X10";
  begin
    process
    begin
      report to_string(a and b);
      report to_string(a * b);
      report to_string(a sra 1);
      report to_string(a srl 1);
      report to_string(a sla -1);
      report to_string(a rol 2);
      report to_string(a ?= b);
      report integer'image(find_leftmost(a, '0'));
      report integer'image(find_rightmost(a, '1'));
      report to_ostring(a);
      report to_string(saturate(a));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- ADD_CARRY and all three TEXTIO radices preserve the binary point. -/
vhdl streams where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.fixed_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal x : sfixed(2 downto -3) := "110101";
    signal y : sfixed(2 downto -3) := "010011";
  begin
    process
      variable s : sfixed(2 downto -3);
      variable c : std_ulogic;
      variable ok : boolean;
      variable l : line;
    begin
      add_carry(x, y, '1', s, c);
      report to_string(s) & to_string(c);
      hwrite(l, x);
      report l.all;
      hread(l, s, ok);
      assert ok and s = x severity failure;
      owrite(l, x);
      report l.all;
      oread(l, s, ok);
      assert ok and s = x severity failure;
      write(l, y);
      report l.all;
      read(l, s, ok);
      assert ok and s = y severity failure;
      report to_hstring(s);
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- A carry out of a 125-bit word and a product with 104 fractional bits. -/
vhdl wide where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.fixed_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant a : ufixed(72 downto -52) := (others => '1');
    constant tick : ufixed(-52 downto -52) := "1";
    constant prod : ufixed := a * tick;
    constant exact : ufixed := a + tick;
  begin
    process
    begin
      assert prod'high = 21 and prod'low = -104 severity failure;
      assert exact'high = 73 and exact'low = -52 severity failure;
      assert exact(73) = '1' and (or exact(72 downto -52)) = '0' severity failure;
      assert prod(-104) = '1' and prod(21) = '0' severity failure;
      report to_hstring(exact);
      report to_hstring(prod);
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Non-positional actuals for both a conversion and a resize. -/
vhdl named where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.fixed_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal x : sfixed(1 downto -2) := to_sfixed(right_index => -2, arg => -1.75, left_index => 1);
  begin
    process
    begin
      report to_string(x);
      report to_string(resize(round_style => fixed_truncate, right_index => 0, left_index => 1, arg => x));
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Check recovery after arithmetic errors, unknown inputs and malformed grouped digits. -/
vhdl diagnostics where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;
  use ieee.fixed_float_types.all; use ieee.fixed_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal x : sfixed(1 downto -2) := "1100";
    signal y : sfixed(1 downto -2) := "0000";
    signal z : sfixed(1 downto -2) := "00X1";
    signal fraction : sfixed(-1 downto -3) := "100";
    signal u : ufixed(1 downto -2) := "0100";
    signal weak_low : sfixed(1 downto -2) := "1L01";
    signal weak_high : ufixed(1 downto -2) := "H000";
    signal vacant : sfixed(0 downto 1);
  begin
    process
      variable invalid : ufixed(7 downto -8);
      variable ascending : sfixed(-1 to 7) := "001110010";
      variable recovered : sfixed(7 downto -1);
      variable sum : ufixed(2 downto 0);
      variable floating_bus : ufixed(4 downto 1) := "ZZZZ";
      variable row : line;
      variable good : boolean;
      variable sample : ufixed(3 downto -2);
      variable negative : sfixed(2 downto -1);
    begin
      report to_string(x / y);
      report to_string(x rem y);
      report to_string(x mod y);
      report to_string(reciprocal(y));
      report to_string(to_sfixed(4, x));
      report to_string(to_sfixed(-3.125, x));
      report to_string(to_ufixed(-0.5, 1, -2));
      report to_string(resize(z, 2, -3));
      report to_string(to_01(z));
      report to_string(z + x);
      report integer'image(to_integer(z));
      report boolean'image(x = z);
      report boolean'image(x /= z);
      report integer'image(to_integer(fraction, fixed_saturate, fixed_truncate));
      report to_string(resize(weak_low, 0, -1));
      report to_string(resize(weak_high, 0, -1));
      report to_string(u + (-0.5));
      report to_string(u / (-0.5));
      report "[" & to_string(to_01(vacant)) & "]";
      report "[" & to_string(vacant + x) & "]";
      report boolean'image(vacant = x);
      report to_string(vacant ?= x);
      invalid := from_hstring("00", 7, -8);
      invalid := from_ostring("00", 7, -8);
      recovered := resize(ascending, 7, -1);
      assert recovered = 57 severity failure;
      recovered := resize("0100", 7, -1);
      assert recovered = 0 severity failure;
      assert to_ostring(floating_bus) = "ZZ.Z" severity failure;
      assert to_hstring(floating_bus) = "ZZ.Z" severity failure;
      floating_bus := "Z000";
      assert to_ostring(floating_bus) = "X0.0" severity failure;
      assert to_hstring(floating_bus) = "Z0.0" severity failure;
      row := new string'("2.7 7.5 2.7 tail");
      hread(row, sample);
      assert to_string(sample) = "0010.01" severity failure;
      oread(row, negative);
      assert to_string(negative) = "111.1" severity failure;
      hread(row, sample, good);
      assert good and row.all = " tail" severity failure;
      sum := u + "0001";
      assert sum = 1 severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Expected report payloads before the completion marker. -/
def cases : List (String × VHDLFrontEnd.CST.Tree × List String) :=
  [("arithmetic", arithmetic, ["1101.100", "11110.110", "11100.010", "1111100.11100",
      "1111110.00000", "000.000", "000.000", "00010.100", "110.0", "111110", "0000.110", "D.8"]),
   ("constants", constants, ["00010.011", "0010.0110", "00.10011", "0000.0111",
      "00111.011", "00010.100", "00000100.110", "0010.011", "10.01", "000010.011"]),
   ("policies", policies, ["110.0", "100.00", "1111.0111", "001.11", "110.00"]),
   ("instances", instances, ["001.0", "010.0", "0000001.00000", "0000001.00000"]),
   ("logic", logic, ["010.00", "XXXXXX.XXXX", "111.00", "011.00", "111.00", "001.11",
      "X", "0", "-2", "6.2", "011.11"]),
   ("streams", streams, ["001.0010", "E.A", "6.5", "010.011", "2.6"]),
   ("wide", wide, ["2000000000000000000.0000000000000", "1FFFFF.FFFFFFFFFFFFFFFFFFFFFFFFFF"]),
   ("named", named, ["10.01", "10.0"]),
   ("diagnostics", diagnostics, ["01111.111", "00.01", "10.00", "1111.1", "01.11", "10.00",
      "00.00", "000.X10", "00.00", "XXX.XX", "0", "false", "true", "-1", "1.0", "1.1",
      "001.00", "1111.1111", "[]", "[]", "false", "X"]),
   ("gain", Examples.FixedGain.source, [])]

/-- Distinguish a malformed digit from an incomplete line. The overload
with GOOD consumes the bad character but suppresses its assertion. -/
vhdl failedReads where
  library ieee; use ieee.fixed_pkg.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable l : line;
      variable s : sfixed(3 downto -4);
      variable good : boolean;
    begin
      l := new string'("101");
      read(l, s);
      l := new string'("%tail");
      hread(l, s);
      assert l.all = "tail" severity failure;
      l := new string'("8rest");
      oread(l, s, good);
      assert not good and l.all = "rest" severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- The kinds, severity and suffix are observable by the simulator and TEXTIO caller. -/
private def checkFailedReads : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace failedReads)
  let [short, digit, done] := trace.messages.toList
    | throw (IO.userError s!"unexpected fixed-point reads {repr trace.messages}")
  ensure (short.kind == .report && short.severity == .error &&
    short.text == ":ieee:fixed_generic_pkg:READ(sfixed) End of string encountered") "missing short read"
  ensure (digit.kind == .assertion && digit.severity == .error &&
    digit.text == ":ieee:fixed_generic_pkg:HREAD Error: Read a '%', expected a Hex character (0-F).")
    "missing invalid hexadecimal digit"
  ensure (done.text == "completed") "failed to resume after a fixed-point read"

/-- Every expected error is intentional and must leave the later reports intact. -/
def run : IO Unit := do
  ensure ((← IO.ofExcept Semantic.Fixed.checkBodies) == 394) "fixed-point interface changed"
  checkRounding
  checkFailedReads
  for (name, source, expected) in cases do
    let trace ← IO.ofExcept (LeanVHDL.trace source)
    let notes := trace.messages.toList.filterMap fun m =>
      if m.severity == .note then some m.text else none
    ensure (notes == expected ++ ["completed"]) s!"{name} unexpected reports {notes}"
    let warnings := (trace.messages.filter (·.severity == .warning)).size
    let errors := (trace.messages.filter (·.severity == .error)).size
    if name == "diagnostics" then
      ensure (trace.hasErrors && warnings == 11 && errors == 14) "fixed diagnostics changed"
      let truncated := trace.messages.filter (·.text.endsWith "Vector truncated")
      ensure (truncated.size == 2 && truncated.all (fun m => m.kind == .assertion && m.severity == .warning))
        "HREAD and OREAD must warn once on discarded fractional ones without GOOD"
      let malformed := trace.messages.filter (·.text.contains "Bad string")
      ensure (malformed.size == 2 && malformed.all (·.kind == .assertion))
        "FROM_HSTRING and FROM_OSTRING must raise assertion errors"
      let early ← IO.ofExcept (LeanVHDL.trace source (limits := {stopSeverity := some .error}))
      ensure (early.completion == .severityLimit && early.messages.size == 1)
        "division by zero did not stop at the severity threshold"
    else
      ensure (!trace.hasErrors && warnings == 0) s!"{name} unexpected diagnostics {repr trace.messages}"
    if name == "gain" then
      let view ← IO.ofExcept (Widgets.Waveform.ofTrace trace (some "bench.product"))
      let [row] := view.rows.toList | throw (IO.userError "missing fixed-point waveform")
      let some range := row.vectorRange | throw (IO.userError "missing product bounds")
      ensure (range.left == 3 && range.right == -4 && !row.binary &&
        (← IO.ofExcept trace.toVcd).contains "product[3:-4]") "fixed-point trace lost its range"
  IO.println "Fixed-point arithmetic passed 6,944 quantization checks and 11 VHDL benches."

end LeanVHDLTest.FixedTests
