/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.AsyncFIFO.Design

/-!
# Two asynchronous queues sharing a transfer clock

The first FIFO's registered read output holds one byte between queues.
When the second queue accepts it, the bridge can fetch its replacement
on the same edge. If the second queue fills, the bridge holds the byte
and stops reading until there is space again.
-/

namespace LeanVHDLTest.Examples.AsyncFIFO

/-- Connect two four-byte FIFOs across three independent clock domains. -/
vhdl chain where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity fifo_chain is
    port (source_clk, link_clk, sink_clk, reset : in bit;
          push, pop : in boolean;
          din : in unsigned(7 downto 0);
          dout : out unsigned(7 downto 0);
          full, empty, pending, fetch, send : out boolean);
  end entity;

  architecture rtl of fifo_chain is
    signal first_empty, second_full : boolean;
    signal data : unsigned(7 downto 0);
  begin
    ingress : entity work.async_fifo
      port map (
        wclk  => source_clk,
        rclk  => link_clk,
        reset => reset,
        push  => push,
        pop   => fetch,
        din   => din,
        dout  => data,
        full  => full,
        empty => first_empty
      );

    egress : entity work.async_fifo
      port map (
        wclk  => link_clk,
        rclk  => sink_clk,
        reset => reset,
        push  => send,
        pop   => pop,
        din   => data,
        dout  => dout,
        full  => second_full,
        empty => empty
      );

    send <= reset = '0' and pending and not second_full;
    fetch <= reset = '0' and not first_empty and (not pending or send);

    process(link_clk, reset)
    begin
      if reset = '1' then
        pending <= false;
      elsif rising_edge(link_clk) then
        pending <= fetch or (pending and not send);
      end if;
    end process;
  end architecture;
end vhdl

end LeanVHDLTest.Examples.AsyncFIFO
