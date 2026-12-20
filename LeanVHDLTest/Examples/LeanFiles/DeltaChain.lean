/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Zero-delay propagation through a chain of three signals

This combinational design settles at 0 fs without a clock. Each concurrent
assignment reads the current signal values and schedules its update for the
next delta cycle. Initially `b <= a` and `c <= b` both read zero. When `a`
changes at Δ1, `b <= a` runs again. The change to `b` at Δ2 wakes `c <= b`,
and `c` changes at Δ3. Select a delta in the Infoview to inspect all three.
-/

namespace LeanVHDLTest.Examples.DeltaChain

open LeanVHDL

set_option linter.style.emptyLine false in
/-- A closed testbench with three concurrent assignments. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal a, b, c : bit := '0';
  begin
    a <= '1';
    b <= a;
    c <= b;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.DeltaChain
