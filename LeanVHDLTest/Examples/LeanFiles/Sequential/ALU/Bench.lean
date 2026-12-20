/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Sequential.ALU.Operations

/-!
# Simulating an ALU with an imported package

The testbench uses the operations defined in a second Lean module.
The first sum wraps from seventeen to one. At 2 ns a second addition
starts with a fresh carry and produces fifteen. The selector then chooses
exclusive OR, AND and inversion.
-/

namespace LeanVHDLTest.Examples.Sequential.ALU

set_option linter.style.emptyLine false in
/-- Drive the imported ALU function with two operands and four opcodes. -/
vhdl bench where
  use work.alu_ops.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a : word := "1100";
    signal b : word := "0101";
    signal op : integer range 0 to 3 := 0;
    signal result : word := "0000";
  begin
    b <= "0011" after 2 ns, "1010" after 4 ns;
    op <= 1 after 4 ns, 2 after 6 ns, 3 after 8 ns;
    result <= compute(op, a, b);
  end architecture;
end vhdl

#trace_vhdl bench (imports := [operations])

end LeanVHDLTest.Examples.Sequential.ALU
