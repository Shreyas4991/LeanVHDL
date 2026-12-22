/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Injecting a temporary fault

An input pulse reaches a wire while a testbench holds its value low.
Releasing the wire reveals the current driver value. The next falling
edge passes through normally.
-/

namespace LeanVHDLTest.Examples.Scheduling.ForcedSignal

/-- Compare the source and the observed wire during a three-nanosecond fault. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal stimulus, wire : bit := '0';
  begin
    stimulus <= '1' after 2 ns, '0' after 6 ns;
    wire <= stimulus;

    process
    begin
      wait for 1 ns;
      wire <= force '0';
      wait for 3 ns;
      assert stimulus = '1' and wire = '0';
      wire <= release;
      assert wire = '0';
      wait for 0 ns;
      assert wire = '1' and wire'event;
      wait for 3 ns;
      assert wire = '0';
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Scheduling.ForcedSignal
