-- Copyright (c) 2026 LeanVHDL Contributors.
-- Authors: LeanVHDL Contributors
-- SPDX-License-Identifier: GPL-3.0-only

-- A half adder produces the low bit and carry of a two-input sum.
library ieee;
use ieee.std_logic_1164.all;

entity half_adder is
  port (
    a, b       : in  std_logic;
    sum, carry : out std_logic
  );
end entity;

architecture rtl of half_adder is
begin
  sum   <= a xor b;
  carry <= a and b;
end architecture;
