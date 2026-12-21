/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Comparing IEEE resolution with a wired-OR signal

Two drivers feed both wires. At 2 ns the drivers disagree. The standard
wire shows X while the wired-OR function returns 1. Both agree at 4 ns.
The local function has the same name as the IEEE resolver. Each signal
keeps the function selected by its own subtype declaration.
-/

namespace LeanVHDLTest.Examples.Resolution

/-- Apply the same two driver waveforms to two different resolution functions. -/
vhdl source where
  library ieee; use ieee.std_logic_1164.all;

  entity bench is
  end entity;

  architecture sim of bench is
    function resolved(drivers : std_ulogic_vector) return std_ulogic is
      variable result : std_ulogic := '0';
    begin
      for i in drivers'range loop
        result := result or drivers(i);
      end loop;
      return result;
    end function;

    subtype wired_or is resolved std_ulogic;
    signal a, b : std_ulogic := '0';
    signal standard_wire : std_logic := '0';
    signal or_wire : wired_or := '0';
  begin
    a <= '1' after 2 ns, '0' after 6 ns;
    b <= '1' after 4 ns, '0' after 8 ns;
    standard_wire <= a;
    standard_wire <= b;
    or_wire <= a;
    or_wire <= b;

    process
    begin
      wait for 3 ns;
      assert standard_wire = 'X' and or_wire = '1';
      wait for 2 ns;
      assert standard_wire = '1' and or_wire = '1';
      wait for 4 ns;
      assert standard_wire = '0' and or_wire = '0';
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Resolution
