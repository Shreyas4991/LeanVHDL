/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.UART.Design

/-!
# Sending two bytes on consecutive UART frames

Follow the start bit at 8 ns, the eight data bits and the stop bit
on the serial line. The receiver pulses valid at 165 ns and 325 ns.
Changing the parallel input during transmission tests that the first
byte was latched when the transmitter accepted it.
-/

namespace LeanVHDLTest.Examples.UART

/-- Send 0x96 followed immediately by 0x53. Each bit lasts 16 ns. -/
vhdl loopback where
  entity bench is
  end entity;

  architecture sim of bench is
    signal tx_clk, rx_clk : bit;
    signal reset, serial : bit := '1';
    signal request, ready, valid, framing_error : boolean;
    signal din, dout : bit_vector(7 downto 0);
  begin
    sender : entity work.uart_tx
      port map (
        clk     => tx_clk,
        reset   => reset,
        request => request,
        data    => din,
        ready   => ready,
        tx      => serial
      );

    receiver : entity work.uart_rx
      port map (
        clk           => rx_clk,
        reset         => reset,
        rx            => serial,
        data          => dout,
        valid         => valid,
        framing_error => framing_error
      );

    tx_clk <= not tx_clk after 8 ns when now < 352 ns else '0';
    rx_clk <= not rx_clk after 1 ns when now < 352 ns else '0';
    reset <= '0' after 2 ns;
    request <= true, false after 172 ns;
    din <= x"96", x"53" after 12 ns;

    process
    begin
      wait until valid for 170 ns;
      assert valid and now = 165 ns and dout = x"96" report "first frame" severity failure;
      wait for 2500 ps;
      assert not valid and ready report "stop bit" severity failure;
      wait until valid for 165 ns;
      assert valid and now = 325 ns and dout = x"53" report "second frame" severity failure;
      wait for 20 ns;
      assert not valid and ready and serial = '1' report "line did not idle" severity failure;
      report "completed";
      wait;
    end process;

    assert not framing_error report "unexpected framing error" severity failure;
  end architecture;
end vhdl

#trace_vhdl loopback (imports := [design])

end LeanVHDLTest.Examples.UART
