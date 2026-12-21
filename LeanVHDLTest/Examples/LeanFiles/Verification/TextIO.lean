/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Reading test vectors from STD.TEXTIO.INPUT

Each record supplies one signed sample. The testbench updates the running
sum once per nanosecond and writes one line to OUTPUT. A malformed record
lowers `valid` for one sample period and leaves the sum unchanged.
-/

namespace LeanVHDLTest.Examples.TextIO

/-- Check each conversion before using the value in the accumulator. -/
vhdl source where
  use std.textio.all;

  entity accumulator is
  end entity;

  architecture sim of accumulator is
    signal valid : boolean;
    signal total : integer := 0;
  begin
    process
      variable row, result : line;
      variable sample : integer;
      variable good : boolean;
    begin
      while not endfile(input) loop
        readline(input, row);
        read(row, sample, good);
        valid <= good;
        if good then
          total <= total + sample;
          swrite(result, "sum = ");
          write(result, total + sample, right, 4);
        else
          swrite(result, "skipped ");
          write(result, row.all);
        end if;
        writeline(output, result);
        wait for 1 ns;
      end loop;
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source (inputLines := ["12", "oops", "-5", "3"])

end LeanVHDLTest.Examples.TextIO
