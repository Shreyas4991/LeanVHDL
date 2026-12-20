/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A pulse that only appears in delta cycles

At 17 fs the driver raises `pulse` and lowers it one delta later. Expanding
the deltas reveals a pulse that a settled waveform cannot represent. The
ordinary `marker` transition keeps the physical time visible in both views.
-/

namespace LeanVHDLTest.Examples.Scheduling.Glitch

set_option linter.style.emptyLine false in
/-- Expose a same-time reversal between two ordinary femtosecond transitions. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal marker, pulse : bit;
  begin
    marker <= '1' after 17 fs, '0' after 18 fs;
    process begin
      wait for 17 fs;
      pulse <= '1';
      wait for 0 fs;
      pulse <= '0';
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source (deltas := true)

end LeanVHDLTest.Examples.Scheduling.Glitch
