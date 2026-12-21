/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A two-entry packet buffer

Each slot stores a payload and a header with a tag and a valid bit.
Two writes fill the buffer. A third clock edge invalidates the first
slot without changing its tag or payload. The last read shows that
the other slot is still valid.
-/

namespace LeanVHDLTest.Examples.Records.PacketBuffer

/-- Observe the selected fields after each rising edge. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    type header is record
      tag : integer range 0 to 7;
      valid : bit;
    end record;

    type packet is record
      info : header;
      data : bit_vector(3 downto 0);
    end record;

    type memory is array (0 to 1) of packet;
    signal clk, we, invalidate, valid : bit;
    signal address : integer range 0 to 1;
    signal tag : integer range 0 to 7;
    signal data_in, data_out : bit_vector(3 downto 0);
  begin
    clk <= '1' after 5 ns, '0' after 10 ns, '1' after 15 ns, '0' after 20 ns,
           '1' after 25 ns, '0' after 30 ns, '1' after 35 ns, '0' after 40 ns;
    we <= '1', '0' after 20 ns;
    address <= 0, 1 after 10 ns, 0 after 20 ns, 1 after 30 ns;
    data_in <= "1010", "0101" after 10 ns, "0000" after 20 ns;
    invalidate <= '1' after 20 ns, '0' after 30 ns;

    process(clk)
      variable slots : memory;
    begin
      if rising_edge(clk) then
        if we = '1' then
          slots(address) := (data => data_in, info => (address + 2, '1'));
        elsif invalidate = '1' then
          slots(address).info.valid := '0';
        end if;
        tag <= slots(address).info.tag;
        valid <= slots(address).info.valid;
        data_out <= slots(address).data;
      end if;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Records.PacketBuffer
