/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# An eight-bit processor with five pipeline stages

Fetch reads a combinational instruction ROM. Decode checks for a dependency
on a load. Execute forwards the newest available operands and resolves
branches. Memory reads one of eight bytes, bypassing a simultaneous store.
Writeback commits all register and memory changes in program order.

Register zero always reads as zero. A taken branch or halt invalidates the
two younger instructions. An explicit no-op still retires, while an empty
pipeline slot has its valid bit cleared.
-/

namespace LeanVHDLTest.Examples.Pipeline

/-- The execution unit, pipeline registers, register file and byte memory. -/
vhdl design where
  package cpu_types is
    subtype byte_value is natural range 0 to 255;
    subtype index_t is natural range 0 to 7;
    type bank is array (index_t) of byte_value;
    type opcode is (nop, movi, plus, minus, load, store, beq, halt);
    type instruction is record
      op : opcode;
      rd, ra, rb : index_t;
      arg : byte_value;
    end record;
    type program is array (natural range <>) of instruction;
    type stage is record
      valid : boolean;
      pc : byte_value;
      inst : instruction;
    end record;
    type packet is record
      item : stage;
      value : byte_value;
    end record;
    constant stop_word : instruction := (halt, 0, 0, 0, 0);
    constant bubble : stage := (false, 0, stop_word);
    constant vacant : packet := (bubble, 0);

    function writes(item : stage) return boolean;
    function depends(inst : instruction; source : index_t) return boolean;
  end package;

  package body cpu_types is
    function writes(item : stage) return boolean is
    begin
      case item.inst.op is
        when movi | plus | minus | load => return item.valid and item.inst.rd /= 0;
        when others => return false;
      end case;
    end function;

    function depends(inst : instruction; source : index_t) return boolean is
    begin
      case inst.op is
        when plus | minus | beq => return inst.ra = source or inst.rb = source;
        when store => return inst.ra = source;
        when others => return false;
      end case;
    end function;
  end package body;

  use work.cpu_types.all;

  entity execute_stage is
    port (ex : in stage;
          mem, wb : in packet;
          regs : in bank;
          result : out byte_value;
          taken : out boolean);
  end entity;

  architecture rtl of execute_stage is
    function operand(src : index_t; newer, older : packet; file_data : bank)
      return byte_value is
    begin
      if src = 0 then return 0; end if;
      if writes(newer.item) and newer.item.inst.rd = src then
        return newer.value;
      elsif writes(older.item) and older.item.inst.rd = src then
        return older.value;
      end if;
      return file_data(src);
    end function;
  begin
    process(all)
      variable a, b : byte_value;
    begin
      a := operand(ex.inst.ra, mem, wb, regs);
      b := operand(ex.inst.rb, mem, wb, regs);
      taken <= ex.valid and ex.inst.op = beq and a = b;
      case ex.inst.op is
        when plus => result <= (a + b) mod 256;
        when minus => result <= (a - b) mod 256;
        when movi => result <= ex.inst.arg;
        when store => result <= a;
        when others => result <= 0;
      end case;
    end process;
  end architecture;

  use work.cpu_types.all;

  entity pipeline is
    port (clk, reset : in bit;
          fetched : in instruction;
          pc : out byte_value;
          stalled, taken, halted : out boolean;
          retired : out stage;
          regs, ram : out bank);
  end entity;

  architecture rtl of pipeline is
    signal decoded, ex : stage := bubble;
    signal mem, wb : packet := vacant;
    signal result, memory_value : byte_value;
    signal draining : boolean;
  begin
    alu : entity work.execute_stage
      port map (
        ex     => ex,
        mem    => mem,
        wb     => wb,
        regs   => regs,
        result => result,
        taken  => taken
      );

    stalled <= decoded.valid and ex.inst.op = load and writes(ex)
               and depends(decoded.inst, ex.inst.rd);

    process(all)
      variable addr : index_t;
    begin
      addr := mem.item.inst.arg mod 8;
      if mem.item.inst.op /= load then
        memory_value <= mem.value;
      elsif wb.item.valid and wb.item.inst.op = store and wb.item.inst.arg mod 8 = addr then
        memory_value <= wb.value;
      else
        memory_value <= ram(addr);
      end if;
    end process;

    process(clk)
    begin
      if rising_edge(clk) then
        if reset = '1' then
          pc <= 0;
          decoded <= bubble;
          ex <= bubble;
          mem <= vacant;
          wb <= vacant;
          draining <= false;
        else
          wb <= (mem.item, memory_value);
          mem <= (ex, result);
          if taken or (ex.valid and ex.inst.op = halt) then
            decoded <= bubble;
            ex <= bubble;
            if taken then pc <= ex.inst.arg; else draining <= true; end if;
          elsif stalled then
            ex <= bubble;
          elsif not draining then
            ex <= decoded;
            decoded <= (true, pc, fetched);
            pc <= (pc + 1) mod 256;
          end if;
        end if;
      end if;
    end process;

    process(clk)
    begin
      if rising_edge(clk) then
        if reset = '1' then
          retired <= bubble;
          regs <= (others => 0);
          ram <= (others => 0);
          halted <= false;
        else
          retired <= wb.item;
          if writes(wb.item) then
            regs(wb.item.inst.rd) <= wb.value;
          elsif wb.item.valid and wb.item.inst.op = store then
            ram(wb.item.inst.arg mod 8) <= wb.value;
          elsif wb.item.valid and wb.item.inst.op = halt then
            halted <= true;
          end if;
        end if;
      end if;
    end process;
  end architecture;
end vhdl

end LeanVHDLTest.Examples.Pipeline
