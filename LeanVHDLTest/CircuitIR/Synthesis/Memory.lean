/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.CircuitIR.Synthesis.Fixture

/-!
# Memory and controller synthesis examples

The fixtures combine clocked arrays, constant tables, two write ports and
state stored in signals or variables. Each test includes a reset or explicit
power-up state so both external simulators can agree on the first sample.
-/

namespace LeanVHDLTest.Synthesis

open LeanVHDL ResolvedCore CircuitIR.Netlist VHDLFrontEnd

/-- Same-address writes use statement priority. The two independent read
ports observe forwarded data and held output data respectively. -/
def dual : Fixture := {
  name := "dual", inputs := 9, outputs := 6
  vectors := clocks ["00000000","10000010","01100010","11000010","11010111",
    "00100100","01010000","10100001","00100000","00000000"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity dual is
      port (x : in std_logic_vector(8 downto 0); y : out std_logic_vector(5 downto 0));
    end entity;

    architecture rtl of dual is
      type words is array (6 downto 4) of std_logic_vector(1 downto 0);
      constant rom : words := ("11", "10", "01");
      signal a, b : std_logic_vector(1 downto 0) := "00";
    begin
      process(x)
        variable ram : words := (others => "00");
      begin
        if rising_edge(x(8)) then
          if x(7) = '1' then
            ram(4 + to_integer(unsigned(x(5 downto 4))) mod 3) := x(1 downto 0);
          end if;
          if x(6) = '1' then
            ram(4 + to_integer(unsigned(x(3 downto 2))) mod 3) := not x(1 downto 0);
          else
            b <= ram(4 + to_integer(unsigned(x(3 downto 2))) mod 3);
          end if;
          a <= ram(4 + to_integer(unsigned(x(5 downto 4))) mod 3);
        end if;
      end process;

      y <= a & b & rom(4 + to_integer(unsigned(x(5 downto 4))) mod 3);
    end architecture;
  |] }

/-- A three-state Moore machine exercises state comparison, transitions,
reset and a separate combinational next-state process. -/
def controller : Fixture := {
  name := "controller", inputs := 3, outputs := 2
  vectors := clocks ["00","10","11","10","11","11","10","11","00","11","11","11"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity controller is
      port (x : in std_logic_vector(2 downto 0); y : out std_logic_vector(1 downto 0));
    end entity;

    architecture rtl of controller is
      type phase is (idle, busy, done);
      signal state, upcoming : phase := idle;
    begin
      process(x)
      begin
        if x(1) = '0' then
          state <= idle;
        elsif rising_edge(x(2)) then
          state <= upcoming;
        end if;
      end process;

      process(all)
      begin
        upcoming <= state;
        case state is
          when idle =>
            if x(0) = '1' then
              upcoming <= busy;
            end if;
          when busy =>
            if x(0) = '1' then
              upcoming <= done;
            end if;
          when done => upcoming <= idle;
        end case;
      end process;

      y(1) <= '1' when state = done else '0';
      y(0) <= '1' when state = busy else '0';
    end architecture;
  |] }

/-- A clocked controller writes an indexed word then reads it on the next
edge. Its integer address and enumerated phase both persist across activations. -/
def sequencer : Fixture := {
  name := "sequencer", inputs := 6, outputs := 3
  vectors := clocks ["00000","10000","11001","10010","11111","10000","11010",
    "11100","10100","00000","11101","10000"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity sequencer is
      port (x : in std_logic_vector(5 downto 0); y : out std_logic_vector(2 downto 0) := "000");
    end entity;

    architecture rtl of sequencer is
      type phase is (ready, fetch, publish);
      type words is array (4 to 7) of std_logic_vector(1 downto 0);
      signal ram : words := (others => "00");
    begin
      process(x)
        variable state : phase := ready;
        variable row : integer range 4 to 7 := 4;
      begin
        if rising_edge(x(5)) then
          if x(4) = '0' then
            state := ready;
            row := 4;
            y <= "000";
          else
            y(2) <= '0';
            case state is
              when ready =>
                if x(3) = '1' then
                  row := 4 + to_integer(unsigned(x(2 downto 1)));
                  ram(row) <= x(1 downto 0);
                  state := fetch;
                end if;
              when fetch =>
                y(1 downto 0) <= ram(row);
                state := publish;
              when publish =>
                y(2) <= '1';
                state := ready;
            end case;
          end if;
        end if;
      end process;
    end architecture;
  |] }

end LeanVHDLTest.Synthesis
