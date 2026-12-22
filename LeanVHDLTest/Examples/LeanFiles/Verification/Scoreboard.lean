/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A shared scoreboard with named input and output files

The producer adds one sample per nanosecond. The monitor reads the
running sum halfway through each period and writes a separate record.
The waveform shows the exact sampling instants.
-/

namespace LeanVHDLTest.Examples.Scoreboard

/-- Two processes share one protected variable declared in a package. -/
vhdl source where
  package scores is
    type scoreboard is protected
      procedure add(n : integer);
      impure function total return integer;
    end protected scoreboard;
    shared variable score : scoreboard;
  end package;

  package body scores is
    type scoreboard is protected body
      variable sum : integer := 0;
      procedure add(n : integer) is
      begin
        sum := sum + n;
      end procedure;
      impure function total return integer is
      begin
        return sum;
      end function;
    end protected body scoreboard;
  end package body;

  use std.textio.all; use work.scores.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal observed : integer := 0;
    signal done : boolean := false;
  begin
    process
      file samples : text is "samples.txt";
      variable row : line;
      variable n : integer;
    begin
      while not endfile(samples) loop
        readline(samples, row);
        read(row, n);
        score.add(n);
        wait for 1 ns;
      end loop;
      done <= true;
      wait;
    end process;

    process
      file results : text open write_mode is "totals.txt";
      variable row : line;
    begin
      wait for 500 ps;
      while not done loop
        observed <= score.total;
        write(row, score.total);
        tee(results, row);
        wait for 1 ns;
      end loop;
      wait;
    end process;
  end architecture;
end vhdl

/-- Named TEXT records, independent of the host filesystem. -/
def samples := LeanVHDL.Simulation.Files.ofText [("samples.txt", ["4", "-1", "5"])]

#trace_vhdl source (files := samples)

end LeanVHDLTest.Examples.Scoreboard
