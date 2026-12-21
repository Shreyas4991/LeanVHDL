/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Two-bit Gray code lookup

The address selects one row of a four-by-two matrix. The two output
signals receive the high and low bits together. Only one output changes
between consecutive addresses, including the wrap from three to zero.
-/

namespace LeanVHDLTest.Examples.Arrays.GrayCode

/-- Step through a complete Gray code cycle at five-nanosecond intervals. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    type table is array (0 to 3, 1 downto 0) of bit;
    constant code : table := ("00", "01", "11", "10");
    signal address : integer range 0 to 3;
    signal high_bit, low_bit : bit;
  begin
    address <= 0, 1 after 5 ns, 2 after 10 ns, 3 after 15 ns, 0 after 20 ns;

    process(address)
    begin
      (high_bit, low_bit) <= bit_vector'(code(address, 1), code(address, 0));
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Arrays.GrayCode
