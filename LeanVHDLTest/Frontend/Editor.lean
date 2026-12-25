/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Editor navigation fixtures

The language-server test opens this module and checks both ends of a
reference. Ordinary builds also check documentation extraction, including
comment boundaries and the last port in a list.
-/

namespace LeanVHDLTest.Frontend.Editor

open LeanVHDL LeanVHDL.VHDLFrontEnd

/-- Documentation follows VHDL scopes, declaration order and overloaded profiles. -/
vhdl navigation where
  entity docs_example is
    port (
      --! Shared description.
      a, b : in bit;
      --! This line is detached.

      -- Ordinary comment.
      unused : in bit;
      y : out bit --! Sampled output.
    );
  end entity;

  architecture rtl of docs_example is
    --! Architecture constant.
    constant mask : bit := '1';

    type packet is record
      --! Byte validity flag.
      valid : bit;
    end record;

    --! Select a bit.
    function pick(x : bit) return bit is
    begin
      return x;
    end function;

    --! Convert an integer to a bit.
    function pick(x : integer) return bit is
    begin
      return bit'val(x);
    end function;

    --! Drive a bit.
    procedure drive(signal dest : out bit; value : in bit) is
    begin
      dest <= value;
    end procedure;

    --! Drive an integer.
    procedure drive(signal dest : out bit; value : in integer) is
    begin
      dest <= pick(value);
    end procedure;
  begin
    sample : process(a, b)
      constant initial_mask : bit := mask;
      --! Local copy of the mask.
      variable mask : bit := initial_mask;
      variable data : packet;
    begin
      data.valid := pick(x => a);
      mask := pick(0);
      /* 🕒 */ drive(dest => y, value => data.valid xor MASK);
    end process;
  end architecture;
end vhdl

/-- Extract a particular declaration's description from the lossless syntax. -/
private def description (name : String) : Option String := do
  let symbols := LeanVHDL.Editor.symbols navigation
  return (← symbols.valuesArray.find? (·.token.text == name)).description

#guard description "a" == some "Shared description."
#guard description "b" == some "Shared description."
#guard description "unused" == some ""
#guard description "y" == some "Sampled output."

/-- Term quotations are local and use the exact positions in the Lean buffer. -/
def anonymousDesign : CST.Tree := [vhdl|
  entity single is
    port (
      --! Quoted input.
      pin : in bit;
      result : out bit
    );
  end entity;

  architecture rtl of single is
  begin
    result <= pin;
  end architecture;
|]

/-- A predefined function can be hidden by a local constant. The qualified
name still denotes the function. Reserved words are case insensitive. -/
vhdl timeNames where
  ENTITY timing_example IS
  end entity;

  architecture rtl of timing_example is
    --! Locally chosen delay.
    constant now : time := 3 ns;
  begin
    process
    begin
      wait for NOW;
      assert std.standard.now = 3 ns;
      wait;
    end process;
  end architecture;
end vhdl

/-- First of two independent designs exporting the same primary name. -/
vhdl first where
  entity repeated is
    port (clk : in bit);
  end entity;
end vhdl

/-- A different provider must not silently win by declaration order. -/
vhdl second where
  entity repeated is
    port (clk : in bit);
  end entity;
end vhdl

/-- The formal is ambiguous, but the actual is a local signal. -/
vhdl ambiguous where
  entity consumer is
  end entity;

  architecture rtl of consumer is
    --! Caller clock.
    signal clk : bit;
  begin
    dut : entity work.repeated
      port map (
        clk => clk
      );
  end architecture;
end vhdl

end LeanVHDLTest.Frontend.Editor
