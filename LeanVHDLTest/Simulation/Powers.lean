/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Simulation.Composite

/-!
# Numeric types in RAM depth expressions

A literal raised to an INTEGER power can appear in a discrete range
without an expected result type. These checks cover a changing exponent,
a distinct integer type and an explicit overload for that type.
-/

namespace LeanVHDLTest.Powers

open Composite

/-- A signal exponent changes the result even when the base is a literal. -/
vhdl changing where
  entity bench is
  end entity;

  architecture sim of bench is
    signal n : natural := 2;
    signal seen : boolean;
  begin
    seen <= 2 ** n - 1 = 7;

    process
      variable k : integer := -2;
    begin
      assert 2.0 ** k = 0.25 severity failure;
      wait for 1 ns;
      assert not seen severity failure;
      n <= 3;
      wait for 1 ns;
      assert seen report "exponent did not update" severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- A separately declared integer type cannot replace the predefined exponent. -/
vhdl distinct where
  entity bench is
  end entity;

  architecture sim of bench is
    type other is range 0 to 4;
    constant n : other := 2;
    type words is array (0 to 2 ** n - 1) of bit;
  begin
  end architecture;
end vhdl

/-- An explicitly declared operator can accept that distinct exponent type. -/
vhdl overloaded where
  entity bench is
  end entity;

  architecture sim of bench is
    type other is range 0 to 4;
    function "**"(base : integer; exponent : other) return integer is
    begin
      return base + other'pos(exponent);
    end function;
    constant n : other := 3;
    type words is array (0 to 2 ** n - 1) of bit;
  begin
    process
    begin
      assert words'length = 5 severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Require both the legal overload and the diagnostic for its absence. -/
def cases : List Case :=
  [⟨"changingExponent", changing.source, .complete, none⟩,
   ⟨"distinctExponent", distinct.source, .reject "no compatible subprogram overload", none⟩,
   ⟨"overloadedExponent", overloaded.source, .complete, none⟩]

end LeanVHDLTest.Powers
