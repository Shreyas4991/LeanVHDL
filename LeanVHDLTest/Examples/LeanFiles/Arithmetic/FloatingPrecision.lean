/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Adding a small increment at two precisions

Around 2²⁴ a binary32 number has a spacing of two. Binary64 still
represents each integer in this interval. The two signals show where
an odd increment rounds to the closer even significand.
-/

namespace LeanVHDLTest.Examples.FloatingPrecision

/-- Add one, two and three to 2²⁴, retaining both encodings in the trace. -/
vhdl source where
  library ieee; use ieee.std_logic_1164.all; use ieee.float_pkg.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant base : integer := 16777216;
    signal increment : integer := 1;
    signal single_result : float32;
    signal double_result : float64;
  begin
    increment <= 2 after 10 ns, 3 after 20 ns;
    single_result <= to_float(base, 8, 23) + increment;
    double_result <= to_float(base, 11, 52) + increment;

    process
    begin
      wait for 5 ns;
      assert to_integer(single_result) = base severity failure;
      assert to_integer(double_result) = base + 1 severity failure;
      wait for 10 ns;
      assert to_integer(single_result) = base + 2 severity failure;
      assert to_integer(double_result) = base + 2 severity failure;
      wait for 10 ns;
      assert to_integer(single_result) = base + 4 severity failure;
      assert to_integer(double_result) = base + 3 severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.FloatingPrecision
