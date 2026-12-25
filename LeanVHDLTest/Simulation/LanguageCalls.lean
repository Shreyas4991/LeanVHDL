/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

/-!
# Subprogram names and calls

These self-checking designs distinguish subprogram overloads by their
declarative scope and argument types. Concurrent examples exercise
sensitivity and the passivity requirement on entity statements.
-/

namespace LeanVHDLTest.LanguageTests

/-- The expanded name in the body still denotes the original default,
even though a local constant now hides its simple name. -/
def expandedDefault := r#"package limits is
  constant count : integer := 10;
  subtype height is integer;
end package;

use work.limits.all;

entity bench is
end entity;

architecture rtl of bench is
  subtype length is integer;
  function f(x : height := count) return height;
  constant count : integer := 11;
  function f(x : work.limits.height := work.limits.count) return height is
  begin
    return x;
  end function;
begin
  process
  begin
    assert f = 10 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A different result mark invalidates a body even when the two subtypes
have the same constraints and their overload profiles are identical. -/
def changedResult := expandedDefault.replace "return height is" "return length is"

/-- A subprogram path preserves the declared subtype marks, even when
both parameters have INTEGER as their base type. -/
def procedurePath := r#"entity bench is
end entity;

architecture rtl of bench is
  procedure probe(x : natural; y : integer) is
    variable n : integer := x + y;
  begin
    assert n'path_name = ":bench:probe[natural,integer]:n" severity failure;
    assert n'instance_name = ":bench(rtl):probe[natural,integer]:n" severity failure;
    assert probe'path_name = ":bench:probe[natural,integer]:" severity failure;
  end procedure;
begin
  process
  begin
    probe(1, 2);
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The result mark is part of a function signature. Check a local variable
independently of the function's own attribute. -/
def functionPath := r#"entity bench is
end entity;

architecture rtl of bench is
  function inc(x : natural) return integer is
    variable n : integer := x + 1;
  begin
    assert n'path_name = ":bench:inc[natural return integer]:n" severity failure;
    return n;
  end function;
begin
  process
  begin
    assert inc'path_name = ":bench:inc[natural return integer]:" severity failure;
    assert inc(1) = 2 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Only the enclosing operator body owns the variable selected by its
quoted designator. This is the expanded-name form used in VESTs tc945. -/
def operatorPrefix := r#"entity bench is
end entity;

architecture rtl of bench is
  function "+" (a, b : integer) return bit is
    variable d : integer := 2;
  begin
    if a + b = "+".d then return '1'; end if;
    return '0';
  end function;
begin
  process
    variable result : bit;
  begin
    result := "+"(1, 1);
    assert result = '1' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The literal class distinguishes universal integer and real operands
even when both overloads have the same result type. -/
def literalProfiles := r#"entity bench is
end entity;

architecture rtl of bench is
  function select_type(x : integer) return integer is
  begin
    return 1;
  end function;

  function select_type(x : real) return integer is
  begin
    return 2;
  end function;
begin
  process
  begin
    assert select_type(16#A#) = 1 severity failure;
    assert select_type(10.0) = 2 severity failure;
    assert select_type(2 + 3) = 1 severity failure;
    assert select_type(4.0 / 2.0) = 2 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A concurrent procedure call is sensitive to its input signal. The
output follows both transitions after the specified delay. -/
def concurrentCall := r#"entity bench is
end entity;

architecture rtl of bench is
  signal input, q : bit := '0';
  procedure copy(signal x : in bit; signal y : out bit) is
  begin
    y <= x after 1 ns;
  end procedure;
begin
  copy(input, q);

  process
  begin
    input <= '1';
    wait for 2 ns;
    assert q = '1' severity failure;
    input <= '0';
    wait for 2 ns;
    assert q = '0' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- An entity can invoke a passive procedure with an input signal. -/
def passiveCall := r#"entity bench is
  signal input : bit := '0';
  procedure check(signal x : in bit) is
  begin
    assert x = '0' severity failure;
  end procedure;
begin
  check(input);
end entity;

architecture rtl of bench is
begin
  process
  begin
    report "completed";
    wait;
  end process;
end architecture;"#

end LeanVHDLTest.LanguageTests
