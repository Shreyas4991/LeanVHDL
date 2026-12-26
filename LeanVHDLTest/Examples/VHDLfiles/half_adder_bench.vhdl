-- Copyright (c) 2026 LeanVHDL Contributors.
-- Authors: LeanVHDL Contributors
-- SPDX-License-Identifier: GPL-3.0-only

-- Analyze half_adder.vhdl in CELLS and this testbench in WORK.
-- The two inputs repeat the half adder's truth table every 20 ns.
library cells;
library ieee;
use ieee.std_logic_1164.all;

entity half_adder_bench is
end entity;

architecture sim of half_adder_bench is
  signal a, b : std_logic := '0';
  signal sum, carry : std_logic;
begin
  dut : entity cells.half_adder
    port map (
      a     => a,
      b     => b,
      sum   => sum,
      carry => carry
    );

  a <= not a after 5 ns;
  b <= not b after 10 ns;

  -- Sample between input changes, after the outputs have settled.
  check_outputs : process
  begin
    wait for 1 ns;
    loop
      assert sum = (a xor b) and carry = (a and b)
        report "Incorrect half adder output" severity failure;
      wait for 5 ns;
    end loop;
  end process;
end architecture;
