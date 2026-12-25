/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

/-!
# Array-valued associations in aggregates

The length of a vector actual determines how many positions it occupies.
These tests separate a returned aggregate, a constrained local variable
and a single range association so each compiler path runs independently.
-/

namespace LeanVHDLTest.LanguageTests

/-- A function can return a vector with bounds inferred from its elements. -/
def dynamicSequence := r#"entity bench is
end entity;

architecture rtl of bench is
  function pad(x : bit_vector) return bit_vector is
  begin
    return ('1', x, '0');
  end function;
  constant padded : bit_vector := pad("011");
begin
  process
    variable middle : bit_vector(4 downto 2) := "011";
    variable empty : bit_vector(1 to 0);
  begin
    assert padded = "10110" and padded'left = 0 and padded'right = 4 severity failure;
    assert pad(middle) = padded severity failure;
    assert pad(empty) = "10" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The target range depends on the argument length at call time. -/
def dynamicTarget := r#"entity bench is
end entity;

architecture rtl of bench is
  function wrapped(x : bit_vector) return bit_vector is
    variable result : bit_vector(x'length + 1 downto 0);
  begin
    result := ('1', x, '0');
    return result;
  end function;
begin
  process
    variable middle : bit_vector(4 downto 2) := "011";
  begin
    assert wrapped(middle) = "10110" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A lone range may depend on the input. Its value must have matching length. -/
def dynamicChoice := r#"entity bench is
end entity;

architecture rtl of bench is
  function indexed(x : bit_vector) return bit_vector is
    variable result : bit_vector(1 to x'length);
  begin
    result := (1 to x'length => x);
    return result;
  end function;
begin
  process
    variable middle : bit_vector(4 downto 2) := "011";
    variable empty : bit_vector(1 to 0);
  begin
    assert indexed(middle) = "011" severity failure;
    assert indexed(empty) = "" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Reading an association to learn its length must not repeat a call. -/
def sequenceOnce := r#"entity bench is
end entity;

architecture rtl of bench is
  impure function middle return bit_vector is
  begin
    report "evaluated";
    return "10";
  end function;
begin
  process
    variable bits : bit_vector(3 downto 0);
  begin
    bits := ('0', middle, '1');
    assert bits = "0101" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- RANGE and REVERSE_RANGE follow the actual direction in each instance. -/
def openPortRange := r#"entity scan is
  port (x : in bit_vector; q : out integer);
end entity;

architecture rtl of scan is
begin
  process(x)
    variable n : integer;
  begin
    n := 0;
    for i in x'range loop
      n := 10 * n + i;
    end loop;
    for i in x'reverse_range loop
      n := 10 * n + i;
    end loop;
    q <= n;
  end process;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  signal a : bit_vector(3 downto 1);
  signal b : bit_vector(1 to 3);
  signal lhs, rhs : integer;
begin
  down : entity work.scan port map (a, lhs);
  up : entity work.scan port map (b, rhs);

  process
  begin
    wait for 1 ns;
    assert lhs = 321123 and rhs = 123321 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- String literals and positional aggregates retain a generic left bound. -/
def genericIndex := r#"entity bench is
  generic (offset : integer := 7);
end entity;

architecture rtl of bench is
  subtype slots is integer range offset downto offset - 6;
  type bus_t is array (slots range <>) of bit;
  constant word : bus_t := "110";
  constant mask : bus_t := ('1', '0', '1');
begin
  process
  begin
    assert word'left = 7 and word'right = 5 severity failure;
    assert mask'left = 7 and mask'right = 5 severity failure;
    assert word(6) = '1' and mask(6) = '0' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

end LeanVHDLTest.LanguageTests
