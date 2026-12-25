/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Pipeline.Design

/-!
# Forwarding a loaded byte to a branch

The program doubles seven, stores fourteen and loads the same address.
At 55 ns the branch needs the pending load and decode stalls for one cycle.
At 75 ns the comparison succeeds. The branch skips a store and a register
write. Watch stalled, taken, retired.pc, regs(5) and ram(3) in the waveform.
The halt at 145 ns leaves seven in register five and fourteen in memory.
-/

namespace LeanVHDLTest.Examples.Pipeline

/-- Both the branch and the halt have younger instructions with visible side effects. -/
vhdl demo where
  use work.cpu_types.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant code : program(0 to 10) := (
      (movi, 1, 0, 0, 7),
      (plus, 2, 1, 1, 0),
      (store, 0, 2, 0, 3),
      (load, 3, 0, 0, 3),
      (beq, 0, 3, 2, 7),
      (store, 0, 0, 0, 3),
      (movi, 4, 0, 0, 99),
      (minus, 5, 3, 1, 0),
      stop_word,
      (movi, 5, 0, 0, 255),
      (store, 0, 0, 0, 3));
    signal clk, reset : bit;
    signal fetched : instruction;
    signal pc : byte_value;
    signal stalled, taken, halted : boolean;
    signal retired : stage;
    signal regs, ram : bank;
  begin
    fetched <= code(pc) when pc <= code'high else stop_word;

    cpu : entity work.pipeline
      port map (
        clk     => clk,
        reset   => reset,
        fetched => fetched,
        pc      => pc,
        stalled => stalled,
        taken   => taken,
        halted  => halted,
        retired => retired,
        regs    => regs,
        ram     => ram
      );

    clk <= not clk after 5 ns when now < 180 ns else '0';
    reset <= '1', '0' after 10 ns;

    process
    begin
      wait until stalled for 60 ns;
      assert stalled and now = 55 ns report "missing load stall" severity failure;
      wait until taken for 30 ns;
      assert taken and now = 75 ns report "branch did not forward" severity failure;
      wait until halted for 90 ns;
      assert halted and now = 145 ns report "incorrect halt cycle" severity failure;
      wait for 35 ns;
      assert regs(2) = 14 and regs(3) = 14 and regs(4) = 0 and regs(5) = 7 and ram(3) = 14
        report "wrong result or squashed operation committed" severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl demo (imports := [design])

end LeanVHDLTest.Examples.Pipeline
