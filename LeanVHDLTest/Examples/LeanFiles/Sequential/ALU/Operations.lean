/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Arithmetic and logic operations on four-bit words

The package exports a single operation selector. Its body uses a private
ripple-carry adder for addition modulo sixteen. Each invocation starts with
a fresh carry bit and accumulates the result from the least significant bit.
-/

namespace LeanVHDLTest.Examples.Sequential.ALU

set_option linter.style.emptyLine false in
/-- A package declaration and its body, imported together by the ALU bench. -/
vhdl operations where
  package alu_ops is
    subtype word is bit_vector(3 downto 0);
    function compute(op : integer; a, b : word) return word;
  end package;

  package body alu_ops is
    function add_words(a, b : word) return word is
      variable result : word := "0000";
      variable carry : bit := '0';
    begin
      for i in 0 to 3 loop
        result(i) := a(i) xor b(i) xor carry;
        carry := (a(i) and b(i)) or (carry and (a(i) xor b(i)));
      end loop;
      return result;
    end function;

    function compute(op : integer; a, b : word) return word is
    begin
      case op is
        when 0 => return add_words(a, b);
        when 1 => return a xor b;
        when 2 => return a and b;
        when others => return not a;
      end case;
    end function;
  end package body;
end vhdl

end LeanVHDLTest.Examples.Sequential.ALU
