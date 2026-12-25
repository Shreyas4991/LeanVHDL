/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Comparing signals across instances

Two instances of the same leaf receive different inputs. Open Signals in the
waveform to isolate an instance. Both ports named `x` navigate to the same
declaration, while their paths and effective values distinguish the instances.
-/

namespace LeanVHDLTest.Examples.Hierarchy

/-- A direct port connection and a port driven by a dynamic expression. -/
vhdl source where
  entity leaf is
    port (x : in bit; y : out bit);
  end entity;

  architecture rtl of leaf is
  begin
    y <= x;
  end architecture;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a, b, c : bit;
  begin
    a <= '1';

    direct_map : entity work.leaf
      port map (
        x => a,
        y => b
      );

    expression_map : entity work.leaf
      port map (
        x => not a,
        y => c
      );
  end;
end vhdl

#trace_vhdl source (top := "bench")

end LeanVHDLTest.Examples.Hierarchy
