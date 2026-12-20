/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A clocked four-bit bus transceiver

At the rising edge the transceiver drives a word or releases all four lines.
At the falling edge it samples the resolved bus, including any contention
with other transceivers. The two processes share a bidirectional port.
-/

namespace LeanVHDLTest.Examples.SharedBus

set_option linter.style.emptyLine false in
/-- A reusable device with registered drive and readback on opposite clock edges. -/
vhdl transceiver where
  library ieee;
  use ieee.std_logic_1164.all;

  entity transceiver is
    port (
      clk, enable : in std_logic;
      payload : in std_logic_vector(3 downto 0);
      pins : inout std_logic_vector(3 downto 0) := "ZZZZ";
      sampled : out std_logic_vector(3 downto 0)
    );
  end entity;

  architecture rtl of transceiver is
  begin
    process begin
      wait until rising_edge(clk);
      if enable = '1' then
        pins <= payload;
      else
        pins <= "ZZZZ";
      end if;
    end process;
    process(clk) begin
      if falling_edge(clk) then
        sampled <= pins;
      end if;
    end process;
  end architecture;
end vhdl

end LeanVHDLTest.Examples.SharedBus
