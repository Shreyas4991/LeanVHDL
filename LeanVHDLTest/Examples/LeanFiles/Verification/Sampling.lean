/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Seeing a failed assertion in the waveform

At 2 ns the checker samples a signal one delta too early. The warning
links to the assertion in the procedure. Select its timestamp to see
the old value, then move one delta forward to see the new one.
-/

namespace LeanVHDLTest.Examples.Verification.Sampling

set_option linter.style.emptyLine false in
/-- Share the assertion between the two sample points in the testbench. -/
vhdl checks where
  package observations is
    procedure check_high(value : bit);
  end package;

  package body observations is
    procedure check_high(value : bit) is
    begin
      assert value = '1' report "Early sample was " & bit'image(value) severity warning;
    end procedure;
  end package body;
end vhdl

set_option linter.style.emptyLine false in
/-- Only the first call fails. The zero-duration wait advances one delta. -/
vhdl bench where
  use work.observations.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a, y : bit;
  begin
    a <= '1' after 2 ns;
    y <= a;

    checker : process
    begin
      wait on a;
      check_high(y);
      wait for 0 ns;
      check_high(y);
      report "Second sample was " & bit'image(y);
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl bench (imports := [checks]) (deltas := true)

end LeanVHDLTest.Examples.Verification.Sampling
