/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Replacing the rest of a pending waveform

At 2 ns the process replaces the transactions due at and after 8 ns.
The edge at 5 ns survives. At 8 ns the replacement holds the line high
until 10 ns. The original waveform remains visible on reference.
-/

namespace LeanVHDLTest.Examples.Delay.Cancellation

set_option linter.style.emptyLine false in
/-- Revise a single driver while its first transaction is pending. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal reference, revised : bit;
  begin
    reference <= transport '1' after 5 ns, '0' after 8 ns, '1' after 12 ns;
    process begin
      revised <= transport '1' after 5 ns, '0' after 8 ns, '1' after 12 ns;
      wait for 2 ns;
      revised <= transport '1' after 6 ns, '0' after 8 ns;
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Delay.Cancellation
