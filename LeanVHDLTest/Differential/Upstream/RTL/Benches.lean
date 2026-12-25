/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

/-!
# Self-checking benches for upstream RTL

The stimuli and expected values are independent of both simulators. The
upstream designs remain in their original files. Each bench terminates
after a bounded number of clocks and reports completion exactly once.
-/

namespace LeanVHDLTest.Differential.Upstream.RTL

/-- Exercise synchronous reset, division by two and the carry into minutes. -/
def timer : String :=
  "library ieee;
use ieee.std_logic_1164.all;

entity bench is
end entity;

architecture sim of bench is
  signal clk, nrst : std_logic := '0';
  signal seconds, minutes, hours : integer;
begin
  dut : entity work.t18_timer
    generic map(2)
    port map(clk, nrst, seconds, minutes, hours);

  process
    procedure cycle is
    begin
      wait for 5 ns;
      clk <= '1';
      wait for 5 ns;
      clk <= '0';
    end procedure;
  begin
    cycle;
    nrst <= '1';
    for i in 1 to 122 loop
      cycle;
      assert seconds = (i / 2) mod 60 and minutes = i / 120 and hours = 0
        report \"incorrect time at tick \" & integer'image(i) severity failure;
    end loop;
    nrst <= '0';
    cycle;
    assert seconds = 0 and minutes = 0 and hours = 0
      report \"timer retained a count after reset\" severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Fill and drain four batches across pointer wraps. Check that the full queue
ignores writes and that simultaneous reads and writes preserve byte order. -/
def fifo : String :=
  "library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity bench is
end entity;

architecture sim of bench is
  signal clk, push, pop : std_logic := '0';
  signal rst : std_logic := '1';
  signal ready, valid : std_logic;
  signal din, dout : std_logic_vector(7 downto 0);
begin
  dut : entity work.my_fifo
    port map(clk, rst, din, push, ready, dout, valid, pop);

  process
    procedure cycle is
    begin
      wait for 5 ns;
      clk <= '1';
      wait for 5 ns;
      clk <= '0';
    end procedure;

    procedure check_head(n : natural) is
    begin
      assert valid = '1' and dout = std_logic_vector(to_unsigned(n, 8))
        report \"wrong FIFO head at \" & integer'image(n) severity failure;
    end procedure;
  begin
    cycle;
    assert ready = '0' and valid = '0'
      report \"FIFO ready or valid during reset\" severity failure;
    rst <= '0';
    cycle;
    for batch in 0 to 3 loop
      push <= '1';
      pop <= '0';
      for i in 0 to 7 loop
        assert ready = '1'
          report \"FIFO blocked a write before reaching capacity\" severity failure;
        din <= std_logic_vector(to_unsigned(batch * 8 + i, 8));
        cycle;
      end loop;
      din <= x\"FF\";
      for i in 1 to 2 loop
        assert ready = '0'
          report \"FIFO signaled ready while full\" severity failure;
        check_head(batch * 8);
        cycle;
      end loop;
      push <= '0';
      pop <= '1';
      for i in 0 to 7 loop
        check_head(batch * 8 + i);
        cycle;
      end loop;
      assert valid = '0' and ready = '1'
        report \"FIFO did not return to empty after drain\" severity failure;
    end loop;
    pop <= '0';
    push <= '1';
    for i in 32 to 49 loop
      if i >= 34 then
        check_head(i - 2);
        pop <= '1';
      end if;
      din <= std_logic_vector(to_unsigned(i, 8));
      cycle;
    end loop;
    push <= '0';
    check_head(48);
    cycle;
    check_head(49);
    cycle;
    assert valid = '0' and ready = '1'
      report \"FIFO did not drain after concurrent transfers\" severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Loop the serial output back to the receiver. Check data and errors, and
report each latency in clock cycles so the driver can verify the exact timing. -/
def uart (withParity : Bool) : String :=
  let mode := if withParity then "\"even\", true" else "\"none\", false"
  s!"library ieee;
use ieee.std_logic_1164.all;

entity bench is
end entity;

architecture sim of bench is
  signal clk : std_logic := '0';
  signal rst : std_logic := '1';
  signal serial, ready, valid, frame_error, parity_error : std_logic;
  signal send : std_logic := '0';
  signal tx, rx : std_logic_vector(7 downto 0);
begin
  dut : entity work.uart
    generic map(320000, 10000, {mode})
    port map(clk, rst, serial, serial, tx, send, ready, rx, valid, frame_error, parity_error);

  process
    procedure cycle is
    begin
      clk <= '1';
      wait for 5 ns;
      clk <= '0';
      wait for 5 ns;
    end procedure;

    procedure exchange(v : std_logic_vector(7 downto 0)) is
    begin
      for i in 1 to 50 loop
        exit when ready = '1';
        cycle;
      end loop;
      assert ready = '1'
        report \"UART transmitter timeout\" severity failure;
      tx <= v;
      send <= '1';
      wait for 1 ns;
      cycle;
      send <= '0';
      for i in 1 to 450 loop
        cycle;
        assert frame_error = '0' and parity_error = '0'
          report \"UART frame or parity error\" severity failure;
        if valid = '1' then
          report \"sample \" & to_hstring(rx) & \" \" & integer'image(i);
          assert rx = v
            report \"UART received incorrect byte\" severity failure;
          return;
        end if;
      end loop;
      assert false report \"receiver timeout\" severity failure;
    end procedure;
  begin
    for i in 1 to 16 loop
      cycle;
    end loop;
    rst <= '0';
    cycle;
    exchange(x\"A5\");
    exchange(x\"03\");
    exchange(x\"FE\");
    report \"completed\";
    wait;
  end process;
end architecture;"

end LeanVHDLTest.Differential.Upstream.RTL
