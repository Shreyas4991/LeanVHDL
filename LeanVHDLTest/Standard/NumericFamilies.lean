/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Arithmetic.BitAccumulator
import LeanVHDLTest.Standard.Numeric

/-!
# Two-valued arithmetic and the unsigned vector packages

These benches exercise the IEEE contexts, the two distinct pairs of
signed and unsigned types, and the original unsigned wrapper bodies.
Each test checks its own results before emitting a completion report.
The differential runner also checks reports and diagnostic text in GHDL.
-/

namespace LeanVHDLTest.NumericFamilies

open LeanVHDL LeanVHDL.ResolvedCore

/-- Exercise integer and BIT overloads on plain BIT_VECTOR operands. -/
vhdl bitUnsigned where
  library ieee; use ieee.numeric_bit_unsigned.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant init : bit_vector := to_bv(5, 4);
    signal a : bit_vector(7 downto 4) := "1101";
    signal b : bit_vector(2 downto 0) := "101";
  begin
    process
    begin
      assert a > b severity failure;
      assert init = b severity failure;
      assert (a ?= b) = '0' severity failure;
      assert (a + b) = "0010" severity failure;
      assert (a * b) = 65 severity failure;
      assert (a / b) = 2 severity failure;
      assert (a mod b) = 3 severity failure;
      assert (a rem b) = 3 severity failure;
      assert (a - '1') = 12 severity failure;
      assert ('1' + a) = 14 severity failure;
      assert maximum(a, b) = a severity failure;
      assert minimum(a, b) = b severity failure;
      assert resize(b, a) = "0101" severity failure;
      assert init'left = 3 and init'right = 0 severity failure;
      assert find_leftmost(a, '1') = 7 severity failure;
      assert to_integer(to_bv(4, a)) = 4 severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Use STD_LOGIC_VECTOR with both STD_LOGIC_1164 and the unsigned wrapper visible. -/
vhdl logicUnsigned where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std_unsigned.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant init : std_logic_vector := to_slv(5, 4);
    signal a : std_logic_vector(7 downto 4) := "1101";
    signal b : std_logic_vector(2 downto 0) := "101";
  begin
    process
    begin
      assert a > b severity failure;
      assert init = b severity failure;
      assert (a ?= b) = '0' severity failure;
      assert (a + b) = "0010" severity failure;
      assert (a * b) = 65 severity failure;
      assert (a / b) = 2 severity failure;
      assert (a mod b) = 3 severity failure;
      assert (a rem b) = 3 severity failure;
      assert (a - '1') = 12 severity failure;
      assert ('1' + a) = 14 severity failure;
      assert maximum(a, b) = a severity failure;
      assert minimum(a, b) = b severity failure;
      assert resize(b, a) = "0101" severity failure;
      assert init'left = 3 and init'right = 0 severity failure;
      assert find_leftmost(a, '1') = 7 severity failure;
      assert to_integer(to_slv(4, a)) = 4 severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Preserve a signed BIT array’s index labels and sign when resizing or formatting. -/
vhdl bitOperations where
  library ieee; use ieee.numeric_bit.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a : signed(1 to 5) := "10111";
  begin
    process
      variable l : line;
      variable b : signed(4 downto 0);
      variable ok : boolean;
    begin
      assert a = -9 severity failure;
      assert (a ?< 16) = '1' severity failure;
      assert find_leftmost(a,'1') = 1 severity failure;
      assert resize(a, 3) = "111" severity failure;
      assert (or a) = '1' severity failure;
      assert (a xor '1') = "01000" severity failure;
      assert to_hstring(a) = "F7" severity failure;
      assert to_string(a) = "10111" severity failure;
      assert to_ostring(a) = "67" severity failure;
      hwrite(l, a);
      hread(l, b, ok);
      assert ok and b = a severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Check the package diagnostic names and the results retained after truncation. -/
vhdl bitWarnings where
  library ieee; use ieee.numeric_bit.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal x : unsigned(2 downto 0) := "011";
  begin
    process
    begin
      report to_string(to_unsigned(8, 3));
      report to_string(to_signed(4, 3));
      report to_string(x + 9);
      report to_string(9 * x);
      report to_string(32 / x);
      assert to_string(x ?< 9) = "1" severity failure;
      assert to_integer(unsigned'("")) = 0 severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Resolve the nine-valued arithmetic declarations through IEEE_STD_CONTEXT. -/
vhdl standardContext where
  library ieee; context ieee.ieee_std_context;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a : signed(3 downto 0) := "1101";
  begin
    process
    begin
      assert a + 2 = -1 severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Keep the two numeric packages distinct even when both sets of overloads are visible. -/
vhdl bothFamilies where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_bit.all; use ieee.numeric_std.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal u : ieee.numeric_bit.unsigned(1 to 5) := "11100";
    signal v : ieee.numeric_std.unsigned(1 to 5) := "10101";
  begin
    process
    begin
      assert to_integer(u) = 28 and to_integer(v) = 21 severity failure;
      assert to_integer(to_unsigned(17, u)) = 17 severity failure;
      assert to_integer(to_unsigned(17, v)) = 17 severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Read signed partial digits with sign extension in both bases. -/
vhdl signedIO where
  library ieee; context ieee.ieee_bit_context; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal s : signed(4 downto 0) := "11011";
  begin
    process
      variable l : line;
      variable x : signed(4 downto 0);
      variable ok : boolean;
    begin
      hwrite(l, s);
      assert l.all = "FB" severity failure;
      hread(l, x, ok);
      assert ok and x = s severity failure;
      owrite(l, s);
      assert l.all = "73" severity failure;
      oread(l, x, ok);
      assert ok and x = s severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Import the compatibility package alongside the logic I/O declarations. -/
vhdl logicTextIO where
  library ieee; use ieee.std_logic_1164.all; use ieee.std_logic_textio.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a : std_logic := '1';
  begin
    process
      variable l : line;
    begin
      write(l, a);
      assert l.all = "1" severity failure;
      assert to_string(bit'('1')) = "1" severity failure;
      assert to_hstring(bit_vector'("101")) = "5" severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- An implicit conversion between the two element types would change
the meaning of each enumeration position. -/
vhdl mixedFamilies where
  library ieee; use ieee.std_logic_1164.all;
  use ieee.numeric_std.all; use ieee.numeric_bit.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal bits : ieee.numeric_bit.unsigned(3 downto 0);
    signal levels : ieee.numeric_std.unsigned(3 downto 0);
  begin
    levels <= bits;
  end architecture;
end vhdl

/-- Repeat a NUMERIC_STD test with BIT elements. Changing only the
imports keeps the two sets of inputs and operations identical. -/
private def usingBit (tree : VHDLFrontEnd.CST.Tree) : IO VHDLFrontEnd.CST.Tree := do
  let source := tree.source.replace
    "use ieee.std_logic_1164.all; use ieee.numeric_std.all;" "use ieee.numeric_bit.all;"
  unless source != tree.source do
    throw (IO.userError "the shared bench did not import NUMERIC_BIT")
  return (← IO.ofExcept (SourceFile.ofText "numeric_bit.vhdl" source)).tree

/-- All four-bit signed and unsigned operand pairs with BIT elements. -/
def bitPairs : IO VHDLFrontEnd.CST.Tree :=
  usingBit StandardNumeric.pairs

/-- Check the result of continuing past a DIVMOD error with BIT elements. -/
def bitZeroDivisor : IO VHDLFrontEnd.CST.Tree :=
  usingBit StandardNumeric.zeroDivisor

/-- Array equality retains its positional meaning without a numeric wrapper. -/
vhdl positionalEquality where
  entity bench is
  end entity;

  architecture sim of bench is
    signal a : bit_vector(3 downto 0) := "0101";
    signal b : bit_vector(2 downto 0) := "101";
  begin
    process
    begin
      assert not (a = b) severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Signed reads consume a complete group before checking sign extension.
The GOOD overload suppresses the assertion and leaves the next field. -/
vhdl truncatedDigits where
  library ieee; use ieee.numeric_std.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable row : line;
      variable n : signed(4 downto 0);
      variable good : boolean;
    begin
      row := new string'("80 20 80 tail");
      hread(row, n);
      oread(row, n);
      hread(row, n, good);
      assert not good and row.all = " tail" severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Native and live comparisons use the same testbench sources. -/
def benches : List (String × VHDLFrontEnd.CST.Tree) :=
  [("bit_unsigned", bitUnsigned), ("std_unsigned", logicUnsigned), ("bit_ops", bitOperations),
   ("bit_warnings", bitWarnings), ("std_context", standardContext), ("coexistence", bothFamilies),
   ("signed_io", signedIO), ("logic_textio", logicTextIO),
   ("positional_equality", positionalEquality), ("bit_accumulator", Examples.BitAccumulator.source)]

/-- Verify that implicit conversions across numeric packages are rejected at the use site. -/
def checkMixedFamilies : IO Unit := do
  let .error [bad] := Simulation.runFiles [{name := "mixed", tree := mixedFamilies}] {entity := "bench"}
    | throw (IO.userError "implicit conversion between numeric packages was accepted")
  unless bad.code == .typeMismatch && bad.origin.span.isSome do
    throw (IO.userError s!"unexpected mixed-family diagnostic {repr bad}")

/-- Check the installed package identities, arithmetic and diagnostic paths. -/
def run : IO Unit := do
  let file : SourceFile := {name := "both", tree := bothFamilies}
  let index ← IO.ofExcept ((indexFiles [file]).mapError reprStr)
  let lib ← IO.ofExcept ((Semantic.analyzeIndex index).mapError reprStr)
  unless lib.numericBitScope.isSome && lib.numericScope.isSome &&
      lib.numericBitScope != lib.numericScope do
    throw (IO.userError "the two numeric packages must retain distinct scopes")
  checkMixedFamilies
  StandardNumeric.checkPairs (← bitPairs)
  let truncated ← IO.ofExcept (LeanVHDL.trace truncatedDigits)
  unless truncated.messages.map (·.text) == #["NUMERIC_STD.HREAD Error: Signed vector truncated",
      "NUMERIC_STD.OREAD Error: Signed vector truncated", "completed"] &&
      (truncated.messages.take 2).all (fun m => m.kind == .assertion && m.severity == .error) do
    throw (IO.userError s!"incorrect signed read diagnostic {repr truncated.messages}")
  let zero ← IO.ofExcept (LeanVHDL.trace (← bitZeroDivisor))
  let errors := zero.messages.filter (·.severity == .error)
  unless zero.hasErrors && errors.size == 3 && errors.all (fun m =>
      m.kind == .assertion && m.text == "NUMERIC_BIT.DIVMOD: DIV, MOD, or REM by zero") &&
      (zero.messages.filter (·.severity == .note)).map (·.text) == Array.replicate 3 "0000" do
    throw (IO.userError s!"unexpected NUMERIC_BIT division result {repr zero.messages}")
  for (name, source) in benches do
    let trace ← IO.ofExcept (LeanVHDL.trace source)
    unless !trace.hasErrors && trace.messages.back?.any (·.text == "completed") do
      throw (IO.userError s!"{name} did not complete successfully {repr trace.messages}")
    if name == "bit_accumulator" then
      let view ← IO.ofExcept (Widgets.Waveform.ofTrace trace (some "bench.total"))
      let [row] := view.rows.toList | throw (IO.userError "missing accumulator row")
      let vcd ← IO.ofExcept trace.toVcd
      unless !row.binary && row.vectorRange.isSome && vcd.contains "total[3:0]" &&
          (row.samples.map (·.value)) == #["0000", "1101", "0010", "0101"] do
        throw (IO.userError "the waveform or VCD lost a NUMERIC_BIT vector")
    if name == "bit_warnings" then
      let warnings := trace.messages.filter (·.severity == .warning)
      unless warnings.size == 6 && warnings.all (·.text.startsWith "NUMERIC_BIT.") &&
          (trace.messages.filter (·.severity == .note)).map (·.text) ==
            #["000", "100", "100", "000011", "010", "completed"] do
        throw (IO.userError "incorrect NUMERIC_BIT truncation or null diagnostic")
    else unless trace.messages.size == 1 do
      throw (IO.userError s!"unexpected diagnostic in {name}")
  IO.println "NUMERIC_BIT passed all 256 pairs, contexts, unsigned wrappers and I/O checks."

end LeanVHDLTest.NumericFamilies
