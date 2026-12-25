/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.SharedMemory.Design

/-!
# Partial writes under contention

The two masters start together. A owns the bus through a two-cycle stall
and finishes at 55 ns. B updates the low byte and byte two at 85 ns.
At 115 ns A reads the merged word 11BB33DD. Expand the controller in
the waveform to inspect the latched request and remaining cycles.
-/

namespace LeanVHDLTest.Examples.SharedMemory

/-- Each requester holds its operation until its own acknowledgement. -/
vhdl demo where
  use work.bus_types.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal clk, reset : bit;
    signal a, b : request := inactive;
    signal stall, ack_a, ack_b : boolean;
    signal owner : owner_kind;
    signal q_a, q_b : word;
  begin
    dut : entity work.shared_memory
      port map (
        clk   => clk,
        reset => reset,
        stall => stall,
        a     => a,
        b     => b,
        owner => owner,
        ack_a => ack_a,
        ack_b => ack_b,
        q_a   => q_a,
        q_b   => q_b
      );

    clk <= not clk after 5 ns when now < 150 ns else '0';
    reset <= '1', '0' after 10 ns;
    stall <= true after 30 ns, false after 50 ns;

    process
    begin
      a <= (true, 1, true, "1111", x"11223344");
      wait until ack_a for 70 ns;
      assert ack_a and now = 55 ns report "first grant" severity failure;
      a <= (true, 1, false, "0000", x"00000000");
      wait until ack_a for 70 ns;
      assert ack_a and now = 115 ns and q_a = x"11BB33DD"
        report "wrong byte merge" severity failure;
      a <= inactive;
      wait;
    end process;

    process
    begin
      b <= (true, 1, true, "0101", x"AABBCCDD");
      wait until ack_b for 90 ns;
      assert ack_b and now = 85 ns report "second grant" severity failure;
      b <= inactive;
      wait;
    end process;

    process
    begin
      wait for 149 ns;
      assert owner = idle and not ack_a and not ack_b and q_a = x"11BB33DD"
        and q_b = x"00000000" report "unexpected response" severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl demo (imports := [design])

end LeanVHDLTest.Examples.SharedMemory
