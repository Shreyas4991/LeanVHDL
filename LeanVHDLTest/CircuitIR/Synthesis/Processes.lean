/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.CircuitIR.Synthesis.Fixture

/-!
# Process, clock and datapath synthesis examples

These circuits exercise subprogram returns, copyback, independent clocks,
transparent latch phases and arithmetic at signed boundaries.
-/

namespace LeanVHDLTest.Synthesis

open LeanVHDL ResolvedCore CircuitIR.Netlist VHDLFrontEnd

/-- Early exits, variable copyback and an indexed local write. -/
def priority : Fixture := {
  name := "priority_mux", inputs := 4, outputs := 4, vectors := sweep 4
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity priority_mux is
      port (x : in std_logic_vector(3 downto 0); y : out std_logic_vector(3 downto 0));
    end entity;

    architecture rtl of priority_mux is
      subtype word is std_logic_vector(3 downto 0);

      function select_word(a : word) return word is
      begin
        for i in 3 downto 1 loop
          if a(i) = '1' then
            return std_logic_vector(to_unsigned(i, 4));
          end if;
        end loop;
        return a;
      end function;

      procedure edit(variable v : inout word; a : word) is
      begin
        if a(0) = '0' then
          return;
        end if;
        v(to_integer(unsigned(a(2 downto 1)))) := a(3);
      end procedure;
    begin
      process(all)
        variable v : word;
      begin
        v := select_word(x);
        edit(v, x);
        y <= v;
      end process;
    end architecture;
  |] }

/-- Stored variables expose the new value immediately and signals the old one.
Only the counter is reset asynchronously. -/
def history : Fixture := {
  name := "history", inputs := 3, outputs := 6
  vectors := clocks ["00","01","11","11","10","11","00","10","11","01"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity history is
      port (x : in std_logic_vector(2 downto 0); y : out std_logic_vector(5 downto 0));
    end entity;

    architecture rtl of history is
      signal old, fresh : unsigned(2 downto 0) := "000";
    begin
      process(x)
        variable count : unsigned(2 downto 0) := "000";
      begin
        if x(1) = '0' then
          count := "000";
        elsif rising_edge(x(2)) then
          old <= count;
          if x(0) = '1' then
            count := count + 1;
          end if;
          fresh <= count;
        end if;
      end process;

      y <= std_logic_vector(old & fresh);
    end architecture;
  |] }

/-- Two independent clocks sample pre-edge values, even on coincident edges. -/
def domains : Fixture := {
  name := "domains", inputs := 4, outputs := 2
  vectors := ["0000","0011","1111","0011","1011","1111","0011","0000","1100","0000",
    "0010","0110","1110","0010","1110"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity domains is
      port (x : in std_logic_vector(3 downto 0); y : out std_logic_vector(1 downto 0));
    end entity;

    architecture rtl of domains is
      signal a, b : std_logic := '0';
    begin
      process(x)
      begin
        if rising_edge(x(3)) and x(1) = '1' then
          a <= x(0);
        end if;
      end process;

      process(x)
      begin
        if rising_edge(x(2)) then
          b <= a;
        end if;
      end process;

      y <= a & b;
    end architecture;
  |] }

/-- A feedback path through complementary transparent phases is never
open end to end. Each complete pair of phases toggles the output. -/
def phases : Fixture := {
  name := "phases", inputs := 1, outputs := 2
  vectors := ["0","1","0","1","0","1","0"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity phases is
      port (x : in std_logic_vector(0 downto 0); y : out std_logic_vector(1 downto 0));
    end entity;

    architecture rtl of phases is
      signal a, b : std_logic := '0';
    begin
      process(all)
      begin
        if x(0) = '1' then
          a <= not b;
        end if;
      end process;

      process(all)
      begin
        if x(0) = '0' then
          b <= a;
        end if;
      end process;

      y <= a & b;
    end architecture;
  |] }

/-- Sweep both signs of a shift distance, size-template overloads and
the boundary where a scalar division needs a wider intermediate. -/
def distances : Fixture := {
  name := "distances", inputs := 5, outputs := 16
  vectors := (sweep 5).filter (fun x => !x.endsWith "00")
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity distances is
      port (x : in std_logic_vector(4 downto 0); y : out std_logic_vector(15 downto 0));
    end entity;

    architecture rtl of distances is
      signal a : signed(0 to 2);
      signal b : signed(1 downto 0);
    begin
      a <= signed(x(4 downto 2));
      b <= signed(x(1 downto 0));
      y(15 downto 13) <= std_logic_vector(a sra to_integer(b));
      y(12 downto 10) <= std_logic_vector(a rol to_integer(b));
      y(9 downto 7) <= std_logic_vector(resize(b, a));
      y(6 downto 5) <= std_logic_vector(to_integer(a) / b);
      y(4 downto 3) <= std_logic_vector(b / 4);
      y(2 downto 0) <= std_logic_vector(to_signed(to_integer(b), a));
    end architecture;
  |] }

/-- Exercise guarded signed and unsigned division, mixed fixed-point
arithmetic and positional conversion of an ascending source vector. -/
def ratios : Fixture := {
  name := "ratios", inputs := 5, outputs := 29
  vectors := (sweep 5).filter (fun x => !x.endsWith "00")
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.fixed_pkg.all;

    entity ratios is
      port (x : in std_logic_vector(4 downto 0); y : out std_logic_vector(28 downto 0));
    end entity;

    architecture rtl of ratios is
      signal bits : std_logic_vector(0 to 2);
      signal a : sfixed(1 downto -1);
      signal b : sfixed(0 downto -1);
      signal c : ufixed(1 downto -1);
      signal d : ufixed(0 downto -1);
    begin
      bits <= x(4 downto 2);
      a <= to_sfixed(bits, 1, -1);
      b <= to_sfixed(x(1 downto 0), 0, -1);
      c <= to_ufixed(bits, 1, -1);
      d <= to_ufixed(x(1 downto 0), 0, -1);
      y(28 downto 25) <= to_slv(a + 1);
      y(24 downto 22) <= to_slv(shift_right(a, 1));
      y(21 downto 19) <= to_slv(a xor a);
      y(18 downto 14) <= to_slv(a / b);
      y(13 downto 9) <= to_slv(c / d);
      y(8 downto 4) <= to_slv(c * d);
      y(3 downto 2) <= to_slv(a rem b);
      y(1 downto 0) <= to_slv(a mod b);
    end architecture;
  |] }

/-- Reverse a constrained signal formal relative to its ascending actual.
The variable conversion is applied once on entry and once on copyback. -/
def formals : Fixture := {
  name := "formals", inputs := 2, outputs := 2, vectors := sweep 2
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity formals is
      port (x : in std_logic_vector(1 downto 0); y : out std_logic_vector(1 downto 0));
    end entity;

    architecture rtl of formals is
      subtype word is std_logic_vector(1 downto 0);
      signal wired : std_logic_vector(4 to 5);

      function complement(v : word) return word is
      begin
        return not v;
      end function;

      procedure edit(variable v : inout word) is
      begin
        v(0) := v(0) xor v(1);
      end procedure;

      procedure drive(signal dest : out word; v : word) is
      begin
        dest(1) <= v(0);
        dest(0) <= v(1);
      end procedure;
    begin
      process(all)
        variable t : word;
      begin
        t := x;
        edit(complement(v) => complement(t));
        drive(wired, t);
      end process;

      y <= wired;
    end architecture;
  |] }

end LeanVHDLTest.Synthesis
