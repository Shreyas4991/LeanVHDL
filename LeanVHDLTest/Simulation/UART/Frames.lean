/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.UART.Loopback
import LeanVHDLTest.Simulation.Composite

/-!
# UART framing and sampling with independent clocks

The transmitter check inspects the start, data and stop bits directly.
The receiver check predicts the delivery edge from the nominal start
time, receiver period and phase. A second bench supplies malformed
frames without using the transmitter.
-/

namespace LeanVHDLTest.UART

open Examples.UART Composite

/-- At coincident edges the receiver still sees the previous level.
Count 9.5 bit periods from the first low sample, then allow two edges
for synchronization. All times are in picoseconds. -/
private def delivery (first period frame : Nat) : Nat :=
  let start := 8000 + frame * 160000
  let capture := first + ((start - first) / period + 1) * period
  capture + 78 * period

/-- Generate a receiver clock with a controllable first edge. Schedule
each transition in advance so no delta separates coincident clocks. -/
private def stimulus (half skew : Nat) : String :=
  let deadlines := (List.range 6).map fun i => s!"{delivery (half + skew) (2 * half) i} ps"
  let times := String.intercalate ", " deadlines
  s!"entity bench is
end entity;

architecture sim of bench is
  type message is array (0 to 5) of bit_vector(7 downto 0);
  constant bytes : message := (x\"00\", x\"FF\", x\"55\", x\"AA\", x\"96\", x\"81\");
  type schedule is array (0 to 6) of time;
  constant due : schedule := ({times}, time'high);
  signal tx_clk, rx_clk : bit;
  signal serial, reset : bit := '1';
  signal ready, valid, framing_error : boolean;
  signal request : boolean := true;
  signal din, dout : bit_vector(7 downto 0);
begin
  sender : entity work.uart_tx port map (tx_clk, reset, request, din, ready, serial);
  receiver : entity work.uart_rx port map (rx_clk, reset, serial, dout, valid, framing_error);

  reset <= '0' after 100 ps;
  tx_clk <= not tx_clk after 8 ns when now < 1010 ns else '0';
  process
  begin
    wait for {skew} ps;
    while now < 1010 ns loop
      rx_clk <= not rx_clk after {half} ps;
      wait for {half} ps;
    end loop;
    wait;
  end process;"

/-- Reload the input immediately after acceptance, while the sender is busy.
Inspect the actual wire so complementary bit-order errors cannot cancel. -/
private def transmitter : String :=
  "  process
  begin
    din <= bytes(0);
    for i in bytes'range loop
      wait until rising_edge(tx_clk);
      assert ready report \"missed frame boundary\" severity failure;
      if i < bytes'high then din <= bytes(i + 1); else request <= false; end if;
      wait for 1 ps;
      assert serial = '0' and not ready report \"missing start bit\" severity failure;
      for j in 0 to 7 loop
        wait until rising_edge(tx_clk);
        wait for 1 ps;
        assert serial = bytes(i)(j) and not ready report \"wrong data bit\" severity failure;
      end loop;
      wait until rising_edge(tx_clk);
      wait for 1 ps;
      assert serial = '1' and ready report \"missing stop bit\" severity failure;
    end loop;
    wait;
  end process;"

/-- Check every output pulse and require the previous byte to remain stable between pulses. -/
private def receiver : String :=
  "  process
    variable n : natural := 0;
    variable last : bit_vector(7 downto 0) := (others => '0');
    variable expected : boolean;
  begin
    while now < 1000 ns loop
      wait until rising_edge(rx_clk);
      expected := now = due(n);
      if expected then
        last := bytes(n);
        n := n + 1;
      end if;
      wait for 1 ps;
      assert valid = expected report \"wrong receive cycle\" severity failure;
      assert not framing_error report \"unexpected framing error\" severity failure;
      assert dout = last report \"incorrect or unstable received byte\" severity failure;
    end loop;
    assert n = bytes'length and ready and serial = '1' report \"incomplete stream\" severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- A short low pulse must be ignored. Send a good byte, a low stop bit
and a recovery byte. Reset midway through another frame before retrying. -/
vhdl faults where
  entity bench is
  end entity;

  architecture sim of bench is
    signal clk : bit;
    signal reset, serial : bit := '1';
    signal valid, framing_error : boolean;
    signal dout : bit_vector(7 downto 0);
  begin
    receiver : entity work.uart_rx port map (clk, reset, serial, dout, valid, framing_error);

    clk <= not clk after 1 ns when now < 840 ns else '0';

    process
      procedure frame(value : bit_vector(7 downto 0); stop : bit) is
      begin
        serial <= '0';
        wait for 16 ns;
        for i in 0 to 7 loop
          serial <= value(i);
          wait for 16 ns;
        end loop;
        serial <= stop;
        wait for 16 ns;
        serial <= '1';
        wait for 32 ns;
      end procedure;
    begin
      wait for 2 ns;
      reset <= '0';
      serial <= '0';
      wait for 4 ns;
      serial <= '1';
      wait for 18 ns;
      frame(x"62", '1');
      frame(x"19", '0');
      frame(x"AF", '1');
      serial <= '0';
      wait for 38 ns;
      reset <= '1';
      serial <= '1';
      wait for 6 ns;
      reset <= '0';
      frame(x"34", '1');
      wait;
    end process;

    process
      variable last : bit_vector(7 downto 0) := (others => '0');
    begin
      for i in 1 to 419 loop
        wait for 2 ns;
        assert valid = (now = 182 ns or now = 566 ns or now = 802 ns)
          report "missing or unexpected received byte" severity failure;
        assert framing_error = (now = 374 ns) report "wrong framing error pulse" severity failure;
        if now = 182 ns then last := x"62"; end if;
        if now = 566 ns then last := x"AF"; end if;
        if now = 640 ns then last := x"00"; end if;
        if now = 802 ns then last := x"34"; end if;
        assert dout = last report "corrupt frame changed output" severity failure;
      end loop;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Provide a complete isolated library for each execution. -/
private def fixture (label bench : String) : Case :=
  {label, source := design.source ++ "\n\n" ++ bench, expected := .complete}

/-- Six uninterrupted frames at the specified receiver half-period and phase offset. -/
private def stream (label : String) (half skew : Nat) : Case :=
  fixture label <| String.intercalate "\n\n" [stimulus half skew, transmitter, receiver]

/-- Bracket a transmitter edge by 10 ps, then vary the sampling period by three percent. -/
def cases : List Case :=
  [fixture "loopback" loopback.source,
   stream "coincident" 1000 1000,
   stream "earlySample" 1000 990,
   stream "lateSample" 1000 1010,
   stream "fastReceiver" 970 0,
   stream "slowReceiver" 1030 0,
   fixture "lineFaults" faults.source]

end LeanVHDLTest.UART
