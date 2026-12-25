/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# An eight-bit asynchronous serial link

The transmitter runs at one clock per bit. The receiver has its own
clock at roughly eight times that rate. It checks the start bit near
its center, samples eight bits least significant first and requires one
high stop bit. A bad stop leaves the last good byte intact.
-/

namespace LeanVHDLTest.Examples.UART

/-- Transmit contiguous 8N1 frames and synchronize the incoming line before sampling. -/
vhdl design where
  entity uart_tx is
    port (clk, reset : in bit;
          request : in boolean;
          data : in bit_vector(7 downto 0);
          ready : out boolean;
          tx : out bit := '1');
  end entity;

  architecture rtl of uart_tx is
    signal position : natural range 0 to 9;
    signal saved : bit_vector(7 downto 0);
  begin
    ready <= position = 0 and reset = '0';

    process(clk, reset)
    begin
      if reset = '1' then
        tx <= '1';
        position <= 0;
      elsif rising_edge(clk) then
        case position is
          when 0 =>
            if request then
              saved <= data;
              tx <= '0';
              position <= 1;
            end if;
          when 1 to 8 =>
            tx <= saved(position - 1);
            position <= position + 1;
          when 9 =>
            tx <= '1';
            position <= 0;
        end case;
      end if;
    end process;
  end architecture;

  entity uart_rx is
    port (clk, reset, rx : in bit;
          data : out bit_vector(7 downto 0);
          valid, framing_error : out boolean);
  end entity;

  architecture rtl of uart_rx is
    type phase is (idle, start_bit, payload, stop_bit);
    signal state : phase;
    signal first, sample : bit := '1';
    signal ticks, position : natural range 0 to 7;
    signal assembled : bit_vector(7 downto 0);
  begin
    process(clk, reset)
    begin
      if reset = '1' then
        first <= '1';
        sample <= '1';
      elsif rising_edge(clk) then
        first <= rx;
        sample <= first;
      end if;
    end process;

    process(clk, reset)
    begin
      if reset = '1' then
        state <= idle;
        data <= (others => '0');
        valid <= false;
        framing_error <= false;
      elsif rising_edge(clk) then
        valid <= false;
        framing_error <= false;
        if state = idle then
          if sample = '0' then
            state <= start_bit;
            ticks <= 3;
          end if;
        elsif ticks > 0 then
          ticks <= ticks - 1;
        else
          ticks <= 7;
          case state is
            when start_bit =>
              if sample = '0' then
                state <= payload;
                position <= 0;
              else
                state <= idle;
              end if;
            when payload =>
              assembled(position) <= sample;
              if position = 7 then
                state <= stop_bit;
              else
                position <= position + 1;
              end if;
            when stop_bit =>
              if sample = '1' then
                data <= assembled;
                valid <= true;
              else
                framing_error <= true;
              end if;
              state <= idle;
            when idle => null;
          end case;
        end if;
      end if;
    end process;
  end architecture;
end vhdl

end LeanVHDLTest.Examples.UART
