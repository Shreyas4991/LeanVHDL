/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.CircuitIR.Synthesis.Fixture

/-!
# Synthesizing conversions on child ports

The fixtures expose both the caller's output and the value read inside
the child. The native tests check the truth tables and the differential
driver runs the same designs through GHDL and Verilator.
-/

namespace LeanVHDLTest.Synthesis

open LeanVHDL VHDLFrontEnd

/-- A function reduces the selected upper pair to a parity bit. The
remaining lanes use a type conversion and a direct connection. -/
def mappedOutput : Fixture := {
  name := "mapped_output", inputs := 4, outputs := 3
  vectors := sweep 4
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity source_cell is
      port (d : in std_logic_vector(3 downto 0); q : out std_logic_vector(7 downto 4));
    end entity;

    architecture rtl of source_cell is
    begin
      q <= d;
    end architecture;

    library ieee; use ieee.std_logic_1164.all;

    entity mapped_output is
      port (x : in std_logic_vector(3 downto 0); y : out std_logic_vector(2 downto 0));
    end entity;

    architecture rtl of mapped_output is
      function parity(pair : std_logic_vector) return std_logic is
      begin
        return pair(7) xor pair(6);
      end function;
    begin
      child : entity work.source_cell
        port map (
          d => x,
          parity(q(7 downto 6)) => y(2),
          std_logic(q(5)) => y(1),
          q(4) => y(0)
        );
    end architecture;
  |] }

/-- The caller sees the inverted drive. A nested reader sees the
bit-reversed return value, independently of the direct output path. -/
def mappedBus : Fixture := {
  name := "mapped_bus", inputs := 2, outputs := 4
  vectors := sweep 2
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity reader is
      port (d : in std_logic_vector(1 downto 0); q : out std_logic_vector(1 downto 0));
    end entity;

    architecture rtl of reader is
    begin
      q <= d;
    end architecture;

    library ieee; use ieee.std_logic_1164.all;

    entity io_cell is
      port (
        d : in std_logic_vector(1 downto 0);
        q : inout std_logic_vector(1 downto 0);
        observed : out std_logic_vector(1 downto 0)
      );
    end entity;

    architecture rtl of io_cell is
    begin
      q <= d;
      monitor : entity work.reader
        port map (
          d => q,
          q => observed
        );
    end architecture;

    library ieee; use ieee.std_logic_1164.all;

    entity mapped_bus is
      port (x : in std_logic_vector(1 downto 0); y : out std_logic_vector(3 downto 0));
    end entity;

    architecture rtl of mapped_bus is
      subtype pair is std_logic_vector(1 downto 0);
      signal line : pair;
      function invert(b : pair) return pair is
      begin
        return not b;
      end function;
      function flip(b : pair) return pair is
      begin
        return b(0) & b(1);
      end function;
    begin
      child : entity work.io_cell
        port map (
          d => x,
          invert(q) => flip(line),
          observed => y(1 downto 0)
        );
      y(3 downto 2) <= line;
    end architecture;
  |] }

/-- A storage cell drives an inverted output through a BUFFER port.
An intermediate input change must leave the registered value unchanged. -/
def mappedBuffer : Fixture := {
  name := "mapped_buffer", inputs := 2, outputs := 1
  vectors := ["00","01","11","10","00","10","11"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity capture_cell is
      port (clk, d : in std_logic; q : buffer std_logic := '0');
    end entity;

    architecture rtl of capture_cell is
    begin
      process(clk)
      begin
        if rising_edge(clk) then
          q <= d;
        end if;
      end process;
    end architecture;

    library ieee; use ieee.std_logic_1164.all;

    entity mapped_buffer is
      port (x : in std_logic_vector(1 downto 0); y : out std_logic_vector(0 downto 0));
    end entity;

    architecture rtl of mapped_buffer is
      function invert(b : std_logic) return std_logic is
      begin
        return not b;
      end function;
    begin
      child : entity work.capture_cell
        port map (
          clk => x(1),
          d => x(0),
          invert(q) => y(0)
        );
    end architecture;
  |] }

/-- Add an independent copy of the input to the inverted child drive.
Both the parent and the nested reader must see the resolved levels. -/
def competingBus : IO Fixture := do
  let text := mappedBus.source.source.replace "y(3 downto 2) <= line;"
    "line <= x; y(3 downto 2) <= line;"
  let file ← IO.ofExcept (ResolvedCore.SourceFile.ofText "shared.vhdl" text)
  return {mappedBus with source := file.tree}

end LeanVHDLTest.Synthesis
