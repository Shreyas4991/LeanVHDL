/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Regression tests for upstream array and declaration cases

VESTs tc2463 and the IEEE-SA 200-bit arithmetic tests depend on positional
elements followed by a final others choice. The testbench checks both index
directions, a nonzero left bound, and arithmetic on the resulting sign bit.
The invalid designs exercise declaration and interface checks independently.
-/

namespace LeanVHDLTest.Upstream.Semantics

open LeanVHDL LeanVHDL.ResolvedCore

/-- Distinguish a missing sign bit from a mistake in negation or ABS. -/
vhdl positional where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant mask : bit_vector(2 downto 1) := ('1', others => '0');
    constant flags : bit_vector(5 to 9) := ('0', '1', others => '0');
    constant lowest : signed(199 downto 0) := ('1', others => '0');
    constant largest : signed(199 downto 0) := ('0', others => '1');
  begin
    process
      variable row : line;
    begin
      write(row, mask);
      write(row, flags);
      write(row, lowest(199));
      write(row, abs(lowest + 1) = largest);
      write(row, -largest = lowest + 1);
      writeline(output, row);
      wait;
    end process;
  end architecture;
end vhdl

/-- Test call-time bounds for an unconstrained formal and the warning
from the scalar conversion inside a mixed addition with a metavalue. -/
vhdl mixedOperands where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    function count_bits(v : unsigned) return natural is
    begin
      return v'length;
    end function;
  begin
    process
      variable row : line;
      variable empty : unsigned(0 downto 1);
      variable data : unsigned(1 downto 0) := "0-";
      variable n : natural := 10;
    begin
      write(row, count_bits(empty + data));
      write(row, count_bits(data + data));
      write(row, std_logic_vector(data + n));
      writeline(output, row);
      wait;
    end process;
  end architecture;
end vhdl

/-- Test explicit and implicit condition conversion, including a weak
high IEEE value and a wait that resumes on a BIT signal event. -/
vhdl conditions where
  library ieee; use ieee.std_logic_1164.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal enable : bit := '0';
    signal ready : std_logic := 'H';
  begin
    enable <= '1' after 1 ns;

    process
      variable row : line;
      variable active : bit := '1';
      variable count : natural := 0;
    begin
      assert active;
      while active loop
        if ready then
          count := count + 1;
        end if;
        active := '0';
      end loop;
      write(row, count);
      write(row, ?? active);
      wait until enable;
      write(row, now);
      writeline(output, row);
      wait;
    end process;
  end architecture;
end vhdl

/-- The subtype name in a concurrent assertion is a VHDL identifier
even when the PSL scanner would treat it as a keyword (VESTs tc1735). -/
vhdl booleanPrefix where
  entity bench is
  end entity;

  architecture sim of bench is
    signal flag : boolean;
  begin
    assert flag /= boolean'left report "initial left" severity note;
    flag <= true after 1 ns;
  end architecture;
end vhdl

/-- Require exactly one assertion note before the scheduled event. -/
def checkBooleanPrefix : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace booleanPrefix)
  unless trace.messages.map (·.text) == #["initial left"] &&
      trace.messages.all (·.severity == .note) do
    throw (IO.userError s!"incorrect concurrent assertion {repr trace.messages}")

/-- Require a type or literal diagnostic after a successful parse. -/
private def rejects (declarations : String) : IO Unit := do
  let source := s!"entity bench is
end entity;

architecture sim of bench is
  {declarations}
begin
end architecture;"
  let file ← IO.ofExcept (SourceFile.ofText "invalid.vhdl" source)
  let .error errors := Semantic.Concurrent.analyzeFiles [file]
    | throw (IO.userError s!"incorrectly accepted {declarations}")
  unless errors.any (fun e => e.code == .typeMismatch || e.code == .invalidLiteral) do
    throw (IO.userError s!"unexpected error for {declarations}: {repr errors}")

/-- Run native assertions even when neither upstream collection is installed. -/
def run : IO Unit := do
  checkBooleanPrefix
  let conditionTrace ← IO.ofExcept (LeanVHDL.trace conditions)
  unless !conditionTrace.hasErrors && conditionTrace.outputLines == #["1false1 ns"] do
    throw (IO.userError s!"incorrect condition conversion {conditionTrace.outputLines}")
  let result ← IO.ofExcept (LeanVHDL.trace positional)
  unless !result.hasErrors && result.outputLines == #["10010001truetrue"] do
    throw (IO.userError s!"incorrect positional aggregate result {result.outputLines}")
  let mixed ← IO.ofExcept (LeanVHDL.trace mixedOperands)
  unless !mixed.hasErrors && mixed.outputLines == #["02XX"] &&
      mixed.messages.map (·.text) == #["NUMERIC_STD.TO_UNSIGNED: vector truncated"] &&
      mixed.messages.all (·.severity == .warning) do
    throw (IO.userError s!"unexpected mixed addition result {mixed.outputLines}, {repr mixed.messages}")
  for declarations in [
      "constant a : bit_vector(1 to 3) := ('1', 2 => '1', others => '0');",
      "constant a : bit_vector(1 to 1) := ('1', '0', others => '1');",
      "constant b : bit := '1'; constant flag : boolean := b;",
      "variable invalid : integer;",
      "procedure p is signal invalid : bit; begin null; end procedure;",
      "procedure p is component c end component; begin null; end procedure;",
      "type ptr is access integer; signal link : ptr;",
      "type ptr is access integer; type pair is record p : ptr; end record; type log is file of pair;",
      "type log is file of integer; type ptr is access log;",
      "type grid is array (integer range <>, integer range <>) of bit; type log is file of grid;",
      "component c generic (variable n : integer); end component;",
      "component c port (constant a : in bit); end component;",
      "component c generic (n : out integer); end component;",
      "type distance is range 0 to 100 units m; km = 1000.0 m; end units;",
      "function \"eor\" (n : integer) return integer;",
      "function \"abs\" (n, m : integer) return integer;"] do
    rejects declarations
  for attr in ["stable", "quiet", "transaction", "delayed"] do
    rejects s!"procedure p(signal s : in bit) is begin wait on s'{attr}; end procedure;"

end LeanVHDLTest.Upstream.Semantics
