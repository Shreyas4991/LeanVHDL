/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A self-checking AND gate

The checker changes the inputs and waits for the output to settle. The
assertions report the observed output only on a mismatch. The messages
below the waveform show when the checks started and finished.
-/

namespace LeanVHDLTest.Examples.Verification.AndGate

set_option linter.style.emptyLine false in
/-- Check the high output at 5 ns and the low output at 10 ns. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal a, b, y : bit := '0';
  begin
    y <= a and b;

    checker : process
    begin
      report "Checking the AND gate";
      a <= '1';
      b <= '1';
      wait for 5 ns;
      assert y = '1' report "Expected high, got " & bit'image(y) severity error;

      b <= '0';
      wait for 5 ns;
      assert y = '0' report "Expected low, got " & bit'image(y) severity error;
      report "Checks complete" severity note;
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source (stopSeverity := some .error)

end LeanVHDLTest.Examples.Verification.AndGate
