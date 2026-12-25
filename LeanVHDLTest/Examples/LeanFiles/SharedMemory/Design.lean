/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Two requesters sharing a memory controller with byte enables

A grant lasts until the controller acknowledges the request. The previous
winner yields to the other requester when both are ready. Each operation
takes one to four unstalled cycles after the grant, depending on the word
address. Lane zero selects bits 7 through 0. Synchronous reset discards
a pending request and preserves committed memory.
-/

namespace LeanVHDLTest.Examples.SharedMemory

/-- An arbiter routes requests and responses for eight 32-bit words. -/
vhdl design where
  package bus_types is
    subtype word is bit_vector(31 downto 0);
    subtype address is natural range 0 to 7;
    type request is record
      valid : boolean;
      location : address;
      writing : boolean;
      lanes : bit_vector(3 downto 0);
      data : word;
    end record;
    constant inactive : request := (false, 0, false, "0000", x"00000000");
    type owner_kind is (idle, master_a, master_b);
  end package;

  use work.bus_types.all;

  entity arbiter is
    port (clk, reset : in bit;
          a, b : in request;
          complete, reading : in boolean;
          read_data : in word;
          owner : out owner_kind;
          launch : out request;
          ack_a, ack_b : out boolean;
          q_a, q_b : out word);
  end entity;

  architecture rtl of arbiter is
    signal prefer_b, choose_b : boolean;
  begin
    choose_b <= b.valid and (prefer_b or not a.valid);
    launch <= inactive when owner /= idle else b when choose_b else a;

    process(clk)
    begin
      if rising_edge(clk) then
        ack_a <= false;
        ack_b <= false;
        if reset = '1' then
          owner <= idle;
          prefer_b <= false;
          q_a <= (others => '0');
          q_b <= (others => '0');
        elsif owner = idle then
          if launch.valid then
            owner <= master_b when choose_b else master_a;
          end if;
        elsif complete then
          ack_a <= owner = master_a;
          ack_b <= owner = master_b;
          if reading then
            if owner = master_a then q_a <= read_data; else q_b <= read_data; end if;
          end if;
          prefer_b <= owner = master_a;
          owner <= idle;
        end if;
      end if;
    end process;
  end architecture;

  use work.bus_types.all;

  entity byte_memory is
    port (clk, reset : in bit;
          stall : in boolean;
          launch : in request;
          complete, reading : out boolean;
          read_data : out word);
  end entity;

  architecture rtl of byte_memory is
    type words is array (address) of word;
    signal ram : words := (others => (others => '0'));
    signal current : request := inactive;
    signal remaining : natural range 0 to 4;
  begin
    complete <= remaining = 1 and not stall;
    reading <= not current.writing;
    read_data <= ram(current.location);

    process(clk)
    begin
      if rising_edge(clk) then
        if reset = '1' then
          remaining <= 0;
        elsif remaining = 0 then
          if launch.valid then
            current <= launch;
            remaining <= 1 + launch.location mod 4;
          end if;
        elsif not stall then
          remaining <= remaining - 1;
          if complete and current.writing then
            for lane in 0 to 3 loop
              if current.lanes(lane) = '1' then
                ram(current.location)(8 * lane + 7 downto 8 * lane) <=
                  current.data(8 * lane + 7 downto 8 * lane);
              end if;
            end loop;
          end if;
        end if;
      end if;
    end process;
  end architecture;

  use work.bus_types.all;

  entity shared_memory is
    port (clk, reset : in bit;
          stall : in boolean;
          a, b : in request;
          owner : out owner_kind;
          ack_a, ack_b : out boolean;
          q_a, q_b : out word);
  end entity;

  architecture rtl of shared_memory is
    signal launch : request;
    signal complete, reading : boolean;
    signal read_data : word;
  begin
    control : entity work.arbiter
      port map (
        clk       => clk,
        reset     => reset,
        a         => a,
        b         => b,
        complete  => complete,
        reading   => reading,
        read_data => read_data,
        owner     => owner,
        launch    => launch,
        ack_a     => ack_a,
        ack_b     => ack_b,
        q_a       => q_a,
        q_b       => q_b
      );

    storage : entity work.byte_memory
      port map (
        clk       => clk,
        reset     => reset,
        stall     => stall,
        launch    => launch,
        complete  => complete,
        reading   => reading,
        read_data => read_data
      );
  end architecture;
end vhdl

end LeanVHDLTest.Examples.SharedMemory
