/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Simulation.Delayed

/-!
# Simultaneous driver updates, reset edges and wait deadlines

Two endpoint instances share a resolved bus. Both instance orders must match
a truth table computed from the driver inputs. The other benches check what
clocked processes and suspended procedures see at a cycle boundary.
-/

namespace LeanVHDLTest.Collisions

open Composite

/-- Exercise every transition between the 16 drive pairs in both instance orders. -/
private def handoff (reverse : Bool) : Case :=
  let master := "  master : entity work.endpoint port map (a, line, echo_a);"
  let slave := "  slave : entity work.endpoint port map (b, line, echo_b);"
  let ports := if reverse then [slave, master] else [master, slave]
  let source := "library ieee; use ieee.std_logic_1164.all;

entity endpoint is
  port (drive : in std_logic; pins : inout std_logic; echo : out std_logic);
end entity;

architecture rtl of endpoint is
begin
  pins <= drive;
  echo <= pins;
end architecture;

library ieee; use ieee.std_logic_1164.all;

entity bench is
end entity;

architecture sim of bench is
  signal a, b : std_logic := 'Z';
  signal line, echo_a, echo_b, captured : std_logic;
  signal clk : bit;
  signal calls : natural := 0;
  constant levels : std_logic_vector(0 to 3) := \"Z01X\";

  function expected(pair : natural) return std_logic is
    constant left : std_logic := levels(pair / 4);
    constant right : std_logic := levels(pair mod 4);
  begin
    if left = 'Z' then return right; end if;
    if right = 'Z' or left = right then return left; end if;
    return 'X';
  end function;
begin
" ++ String.intercalate "\n" ports ++
    "

  process(clk, line)
  begin
    if rising_edge(clk) then
      captured <= line;
      calls <= calls + 1;
    end if;
  end process;

  process
    procedure drive(pair : natural) is
    begin
      a <= levels(pair / 4);
      b <= levels(pair mod 4);
    end procedure;

    procedure check_step(old_pair, new_pair : natural) is
      constant prior : std_logic := expected(old_pair);
      constant result : std_logic := expected(new_pair);
      constant previous_calls : natural := calls;
    begin
      clk <= '0';
      drive(old_pair);
      wait for 1 ns;
      assert line = prior and echo_a = prior and echo_b = prior
        report \"wrong initial bus value\" severity failure;
      drive(new_pair);
      wait for 0 ns;
      assert line = prior report \"early port update\" severity failure;
      clk <= '1';
      wait for 0 ns;
      assert line = result and line'event = (prior /= result)
        report \"incorrect resolution\" severity failure;
      assert line'active = (old_pair /= new_pair)
        report \"incorrect activity during handoff\" severity failure;
      if line'event then
        assert line'last_value = prior report \"transient bus value\" severity failure;
      end if;
      wait for 0 ns;
      assert captured = result and echo_a = result and echo_b = result
        report \"clock or readback sampled a partial update\" severity failure;
      assert calls = previous_calls + 1 and not line'active
        report \"duplicate activation\" severity failure;
    end procedure;
  begin
    for old_pair in 0 to 15 loop
      for new_pair in 0 to 15 loop
        check_step(old_pair, new_pair);
      end loop;
    end loop;
    assert calls = 256 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"
  {label := if reverse then "reverseHandoff" else "handoff", source, expected := .complete}

/-- Assert and release reset one delta before, on and one delta after the active edge. -/
private def resets : Case :=
  {label := "resets", expected := .complete, source :=
    "entity bench is
end entity;

architecture sim of bench is
  signal clk, rst : bit;
  signal sync_q, async_q, stage : bit;
begin
  process(clk)
  begin
    if rising_edge(clk) then
      if rst = '1' then
        sync_q <= '0';
      else
        sync_q <= '1';
      end if;
      stage <= sync_q;
    end if;
  end process;

  process(clk, rst)
  begin
    if rst = '1' then
      async_q <= '0';
    elsif rising_edge(clk) then
      async_q <= '1';
    end if;
  end process;

  process
    procedure transition(level : bit; skew : integer) is
      constant prior : bit := sync_q;
      variable sampled : bit;
    begin
      clk <= '0';
      wait for 1 ns;
      if skew < 0 then
        rst <= level;
        wait for 0 ns;
      end if;
      if skew = 0 then rst <= level; end if;
      clk <= '1';
      wait for 0 ns;
      if skew > 0 then sampled := level; else sampled := not level; end if;
      assert rst = not sampled report \"reset at wrong delta\" severity failure;
      if skew > 0 then rst <= level; end if;
      wait for 0 ns;
      assert sync_q = sampled and stage = prior
        report \"clocked stages did not read the same snapshot\" severity failure;
      assert async_q = sampled report \"reset at the clock edge\" severity failure;
      wait for 0 ns;
      assert sync_q = sampled and async_q = (sampled and not level)
        report \"late reset changed the wrong register\" severity failure;
    end procedure;
  begin
    for skew in -1 to 1 loop
      transition('1', skew);
      transition('0', skew);
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Exercise false wakeups, simultaneous events and cancellation of an earlier wait. -/
private def deadline : Case :=
  design "deadline"
    "signal a, b : bit;"
    "a <= '1' after 1 ns, '0' after 2 ns, '1' after 4 ns, '0' after 6 ns, '1' after 7 ns;
  b <= '1' after 4 ns, '0' after 6 ns, '1' after 7 ns;

  process
  begin
    wait on a until b = '1' for 3 ns;
    assert now = 3 ns report \"false condition moved the deadline\" severity failure;
    wait;
  end process;"
    "wait on a, b until a = '1' and b = '1' for 4 ns;
    assert now = 4 ns and a'event and b'event severity failure;
    wait until rising_edge(a) and b = '1' for 5 ns;
    assert now = 7 ns report \"duplicate or missed wakeup\" severity failure;
    wait for 3 ns;
    assert now = 10 ns report \"stale timeout\" severity failure;"

/-- Compare the exact same designs in both simulators. -/
def cases : List Case :=
  [handoff false, handoff true, resets, deadline] ++ Delayed.cases

end LeanVHDLTest.Collisions
