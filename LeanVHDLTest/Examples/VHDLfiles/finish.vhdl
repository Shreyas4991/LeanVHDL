-- Copyright (c) 2026 LeanVHDL Contributors.
-- Authors: LeanVHDL Contributors
-- SPDX-License-Identifier: GPL-3.0-only

-- Check the counter after three rising edges and end the simulation at 25 ns.
use std.env.all;

entity bench is
end entity;

architecture sim of bench is
  signal clk : bit;
  signal count : integer := 0;
begin
  clk <= not clk after 5 ns;

  counter : process(clk)
  begin
    if rising_edge(clk) then
      count <= count + 1;
    end if;
  end process;

  checker : process
  begin
    for expected in 1 to 3 loop
      wait until rising_edge(clk);
      wait for 0 ns;
      assert count = expected report "Unexpected count" severity failure;
    end loop;
    report "Checked " & integer'image(count) & " rising edges";
    finish(status => 0);
  end process;
end architecture;
