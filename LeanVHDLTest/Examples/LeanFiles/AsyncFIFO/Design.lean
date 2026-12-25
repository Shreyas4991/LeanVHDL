/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A FIFO with independent read and write clocks

The RAM writes on the rising write edge and registers its output on an
accepted read. Each side sends a registered Gray pointer through two
flip-flops in the other domain. The extra pointer bit distinguishes a full
queue from an empty one after the address wraps.

This example models digital timing. It assumes clean clock edges and reset
release and does not model metastability or physical routing delays.
-/

namespace LeanVHDLTest.Examples.AsyncFIFO

/-- The address width controls both the RAM depth and the pointer widths. -/
vhdl design where
  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity pointer_sync is
    generic (address_bits : positive);
    port (clk, reset : in bit;
          remote : in unsigned(address_bits downto 0);
          observed : out unsigned(address_bits downto 0) := (others => '0'));
  end entity;

  architecture rtl of pointer_sync is
    signal sample : unsigned(address_bits downto 0) := (others => '0');
  begin
    process(clk, reset)
    begin
      if reset = '1' then
        sample <= (others => '0');
        observed <= (others => '0');
      elsif rising_edge(clk) then
        sample <= remote;
        observed <= sample;
      end if;
    end process;
  end architecture;

  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  entity word_ram is
    generic (address_bits : positive);
    port (wclk, rclk : in bit;
          store, fetch : in boolean;
          waddr, raddr : in unsigned(address_bits - 1 downto 0);
          din : in unsigned(7 downto 0);
          dout : out unsigned(7 downto 0) := (others => '0'));
  end entity;

  architecture rtl of word_ram is
    type words is array (0 to 2 ** address_bits - 1) of unsigned(7 downto 0);
    signal ram : words := (others => (others => '0'));
  begin
    process(wclk)
    begin
      if rising_edge(wclk) and store then
        ram(to_integer(waddr)) <= din;
      end if;
    end process;

    process(rclk)
    begin
      if rising_edge(rclk) and fetch then
        dout <= ram(to_integer(raddr));
      end if;
    end process;
  end architecture;

  library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

  --! Byte FIFO with independent read and write clocks.
  entity async_fifo is
    generic (
      address_bits : positive := 2 --! The FIFO holds 2**address_bits bytes.
    );
    port (
      --! Rising edge accepts a write when push is asserted and the FIFO has space.
      wclk : in bit;
      --! Rising edge accepts a read when pop is asserted and the FIFO has data.
      rclk : in bit;
      reset : in bit;                   --! Active high. Clears both pointers.
      push : in boolean;                --! Request a write in the wclk domain.
      pop : in boolean;                 --! Request a read in the rclk domain.
      din : in unsigned(7 downto 0);    --! Byte sampled on an accepted write.
      dout : out unsigned(7 downto 0);  --! Registered result of the last accepted read.
      full : out boolean;               --! No space available in the write domain.
      empty : out boolean               --! No data available in the read domain.
    );
  end entity;

  architecture rtl of async_fifo is
    subtype pointer is unsigned(address_bits downto 0);
    signal wr, rd, wr_gray, rd_gray : pointer := (others => '0');
    signal seen_wr, seen_rd : pointer;
    signal store, fetch : boolean;

    function gray(n : pointer) return pointer is
    begin
      return n xor shift_right(n, 1);
    end function;

    function opposite(n : pointer) return pointer is
      variable result : pointer := n;
    begin
      result(address_bits downto address_bits - 1) := not n(address_bits downto address_bits - 1);
      return result;
    end function;
  begin
    writer_view : entity work.pointer_sync
      generic map (address_bits => address_bits)
      port map (
        clk      => wclk,
        reset    => reset,
        remote   => rd_gray,
        observed => seen_rd
      );

    reader_view : entity work.pointer_sync
      generic map (address_bits => address_bits)
      port map (
        clk      => rclk,
        reset    => reset,
        remote   => wr_gray,
        observed => seen_wr
      );

    full <= wr_gray = opposite(seen_rd);
    empty <= rd_gray = seen_wr;
    store <= reset = '0' and push and not full;
    fetch <= reset = '0' and pop and not empty;

    memory : entity work.word_ram
      generic map (address_bits => address_bits)
      port map (
        wclk  => wclk,
        rclk  => rclk,
        store => store,
        fetch => fetch,
        waddr => wr(address_bits - 1 downto 0),
        raddr => rd(address_bits - 1 downto 0),
        din   => din,
        dout  => dout
      );

    process(wclk, reset)
    begin
      if reset = '1' then
        wr <= (others => '0');
        wr_gray <= (others => '0');
      elsif rising_edge(wclk) and store then
        wr <= wr + 1;
        wr_gray <= gray(wr + 1);
      end if;
    end process;

    process(rclk, reset)
    begin
      if reset = '1' then
        rd <= (others => '0');
        rd_gray <= (others => '0');
      elsif rising_edge(rclk) and fetch then
        rd <= rd + 1;
        rd_gray <= gray(rd + 1);
      end if;
    end process;
  end architecture;
end vhdl

end LeanVHDLTest.Examples.AsyncFIFO
