/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Choosing a signal type and initial value in the Infoview

Both traces simulate the same entity. Its first generic determines the
type of the two values that follow. The signal changes at 2 ns.
-/

namespace LeanVHDLTest.Examples.GenericOperator

/-- A single timed transition whose two values have the selected type. -/
vhdl transition where
  entity transition is
    generic (type t; first, last : t);
  end entity;

  architecture sim of transition is
    signal value : t := first;
  begin
    value <= last after 2 ns;
  end architecture;
end vhdl

#trace_vhdl transition (genericMap := "t => bit, first => '0', last => '1'")

#trace_vhdl transition (genericMap := "integer, 3, 5")

end LeanVHDLTest.Examples.GenericOperator
