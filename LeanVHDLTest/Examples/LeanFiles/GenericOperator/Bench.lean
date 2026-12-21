/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Applying one operation to two different signal types

A generic package supplies a constant operand and a binary function. The
first instance adds three to a count. The second toggles a bit with XOR.
The two output rows show when each instance reads its own input.
-/

namespace LeanVHDLTest.Examples.GenericOperator

/-- Apply the selected operator with an instance-specific right operand. -/
vhdl operators where
  package operators is
    generic (type t; k : t; function combine(x, y : t) return t);
    function apply(x : t) return t;
  end package;

  package body operators is
    function apply(x : t) return t is
    begin
      return combine(x, k);
    end function;
  end package body;
end vhdl

/-- Show both specializations on the same timeline. -/
vhdl bench where
  entity bench is
  end entity;

  architecture sim of bench is
    package add_three is new work.operators generic map (integer, 3, "+");
    package toggle is new work.operators generic map (bit, '1', "xor");

    signal count, total : integer := 0;
    signal enable, inverted : bit := '0';
  begin
    count <= 4 after 5 ns, 10 after 15 ns;
    enable <= '1' after 10 ns, '0' after 20 ns;

    total <= add_three.apply(count);
    inverted <= toggle.apply(enable);
  end architecture;
end vhdl

#trace_vhdl bench (imports := [operators])

end LeanVHDLTest.Examples.GenericOperator
