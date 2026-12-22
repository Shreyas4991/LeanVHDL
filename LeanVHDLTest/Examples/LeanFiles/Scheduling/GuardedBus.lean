/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A bus and a register sharing one guard

Both drivers turn on at time zero. After enable falls at 1 ns the register
disconnects at 2 ns and holds its last value. The bus disconnects at 3 ns
and resolves to high impedance. Both drivers reconnect at 5 ns.
-/

namespace LeanVHDLTest.Examples.Scheduling.GuardedBus

/-- Compare an explicit delay for the wire with the default for the other
guarded signal declared in this architecture. -/
vhdl source where
  library ieee; use ieee.std_logic_1164.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal enable : boolean := true;
    signal wire : std_logic bus := '0';
    signal held : std_logic register := '0';
    disconnect wire : std_logic after 2 ns;
    disconnect others : std_logic after 1 ns;
  begin
    enable <= false after 1 ns, true after 5 ns;

    gate : block (enable)
    begin
      wire <= guarded transport '1';
      held <= guarded '1';
    end block;

    process
    begin
      wait for 2 ns;
      assert held = '1' and held'active and not held'event;
      assert wire = '1' and not wire'active;
      wait for 1 ns;
      assert wire = 'Z' and wire'event;
      wait for 2 ns;
      wait for 0 ns;
      assert wire = '1' and held = '1';
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Scheduling.GuardedBus
