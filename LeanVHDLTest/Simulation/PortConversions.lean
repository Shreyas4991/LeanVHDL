/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

/-!
# Port conversions on selected and null signals

These designs check both directions of a port association. They distinguish
the signal object from the selected scalar elements, including selections
with no elements at all.
-/

namespace LeanVHDLTest.LanguageTests

/-- A converted output drives only the selected destination. The other
two unresolved bits have their own drivers and must remain independent. -/
def convertedBit := r#"entity source is
  port (q : out bit);
end entity;

architecture rtl of source is
begin
  q <= '1' after 1 ns, '0' after 3 ns;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  signal bits : bit_vector(2 downto 0) := "000";
  function invert(x : bit) return bit is
  begin
    return not x;
  end function;
begin
  bits(2) <= '1';
  bits(0) <= '0';
  child : entity work.source port map (invert(q) => bits(1));

  process
  begin
    wait for 2 ns;
    assert bits = "100" severity failure;
    wait for 2 ns;
    assert bits = "110" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The inverse conversion reads the selected bit on the inward pass.
Feedback exposes a wrong selection even when the parent output looks right. -/
def convertedInout := r#"entity link is
  port (q : inout bit; feedback : out bit);
end entity;

architecture rtl of link is
begin
  q <= '1' after 1 ns, '0' after 3 ns;
  feedback <= q;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  signal bits : bit_vector(2 downto 0) := "000";
  signal copy : bit;
  function invert(x : bit) return bit is
  begin
    return not x;
  end function;
begin
  bits(2) <= '1';
  bits(0) <= '0';
  child : entity work.link port map (invert(q) => invert(bits(1)), feedback => copy);

  process
  begin
    wait for 2 ns;
    assert bits = "100" and copy = '1' severity failure;
    wait for 2 ns;
    assert bits = "110" and copy = '0' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Converting a scalar to a null actual needs no destination slots. -/
def nullActual := r#"entity source is
  port (q : out bit);
end entity;

architecture rtl of source is
begin
  q <= '1' after 1 ns;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  subtype empty is bit_vector(1 to 0);
  signal bits : empty;
  function encode(x : bit) return empty is
  begin
    return "";
  end function;
begin
  child : entity work.source port map (encode(q) => bits);

  process
  begin
    wait for 2 ns;
    assert bits'length = 0 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- An empty selection of a nonempty object must preserve all its bits. -/
def nullSlice :=
  let source := nullActual.replace "bits : empty;" "bits : bit_vector(1 to 2) := \"10\";"
  (source.replace "=> bits);" "=> bits(1 to 0));").replace "bits'length = 0" "bits = \"10\""

/-- A null input to a conversion can produce a nonempty scalar result. -/
def nullFormal := r#"entity source is
  port (q : out bit_vector(1 to 0));
end entity;

architecture rtl of source is
begin
  q <= "" after 1 ns;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  subtype empty is bit_vector(1 to 0);
  signal bits : bit;
  function encode(x : empty) return bit is
  begin
    return '1';
  end function;
begin
  child : entity work.source port map (encode(q) => bits);

  process
  begin
    wait for 2 ns;
    assert bits = '1' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A descending output has independently converted bits. The two
destinations are in reverse declaration order, with a direct middle bit. -/
def selectedOutputs := r#"entity source is
  port (q : out bit_vector(3 downto 1));
end entity;

architecture rtl of source is
begin
  q <= "100" after 1 ns, "011" after 2 ns;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  constant low : natural := 1;
  function high(b : bit) return boolean is
  begin
    return b = '1';
  end function;
  signal a, b : boolean;
  signal middle : bit;
begin
  child : entity work.source
    port map (
      high(q(low)) => a,
      q(2) => middle,
      high(q(3)) => b
    );

  process
  begin
    wait for 1 ns;
    assert not a and middle = '0' and b severity failure;
    wait for 1 ns;
    assert a and middle = '1' and not b severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Conversion receives the bounds of each selected record field slice,
including the direction and nonzero low index. -/
def selectedSlices := r#"package types is
  type packet is record
    data : bit_vector(7 downto 4);
    valid : bit;
  end record;
end package;

use work.types.all;

entity source is
  port (q : out packet);
end entity;

architecture rtl of source is
begin
  q <= ("1001", '1') after 1 ns;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  signal flags : boolean_vector(0 to 1);
  signal valid : bit;
  function first_high(pair : bit_vector) return boolean is
  begin
    assert pair'length = 2 and not pair'ascending severity failure;
    assert pair'left = 7 or pair'left = 5 severity failure;
    return pair(pair'left) = '1';
  end function;
begin
  child : entity work.source
    port map (
      first_high(q.data(7 downto 6)) => flags(0),
      first_high(q.data(5 downto 4)) => flags(1),
      q.valid => valid
    );

  process
  begin
    wait for 2 ns;
    assert flags(0) and not flags(1) and valid = '1' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A conversion runs at initialization and when its source is active.
An unrelated update must leave the count unchanged. A repeated transaction
with no event must still call the function at the correct physical time. -/
def conversionEffects := r#"entity source is
  port (q : out bit);
end entity;

architecture rtl of source is
begin
  q <= '1' after 2 ns, '1' after 4 ns;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  type counter is protected
    procedure increment;
    impure function count return natural;
  end protected counter;

  type counter is protected body
    variable n : natural := 0;
    procedure increment is
    begin
      n := n + 1;
    end procedure;
    impure function count return natural is
    begin
      return n;
    end function;
  end protected body counter;

  shared variable calls : counter;
  signal a : boolean;
  signal unrelated : bit;

  impure function high(b : bit) return boolean is
  begin
    calls.increment;
    assert now = (calls.count - 1) * 2 ns severity failure;
    return b = '1';
  end function;
begin
  child : entity work.source
    port map (
      high(q) => a
    );

  unrelated <= '1' after 1 ns, '0' after 3 ns;

  process
  begin
    assert calls.count = 1 and not a severity failure;
    wait for 1 ns;
    assert calls.count = 1 severity failure;
    wait for 1 ns;
    assert calls.count = 2 and a severity failure;
    wait for 2 ns;
    assert calls.count = 3 and a and a'active and not a'event severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Different converted elements exchange values in both directions.
Feedback observes the effective value on the child side of the mapping. -/
def selectedInout := r#"entity link is
  port (
    q : inout bit_vector(2 downto 1);
    feedback : out bit_vector(2 downto 1)
  );
end entity;

architecture rtl of link is
begin
  q <= "10" after 1 ns, "01" after 3 ns;
  feedback <= q;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  signal flags : boolean_vector(0 to 1);
  signal copy : bit_vector(2 downto 1);
  function high(b : bit) return boolean is
  begin
    return b = '1';
  end function;
  function encode(b : boolean) return bit is
  begin
    if b then return '1'; end if;
    return '0';
  end function;
begin
  child : entity work.link
    port map (
      high(q(1)) => encode(flags(0)),
      high(q(2)) => encode(flags(1)),
      feedback => copy
    );

  process
  begin
    wait for 2 ns;
    assert not flags(0) and flags(1) and copy = "10" severity failure;
    wait for 2 ns;
    assert flags(0) and not flags(1) and copy = "01" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The selected formal and the local constant have the same spelling.
Only the root denotes the child port. The selector denotes the constant. -/
def shadowedPortIndex := selectedOutputs.replace "low" "q"

/-- A generic is globally static, which is insufficient for an individual
formal selector even when its default is a numeric literal. -/
def nonstaticPortIndex :=
  selectedOutputs.replace "  constant low : natural := 1;\n" ""
    |>.replace "entity bench is" "entity bench is\n  generic (low : natural := 1);"

end LeanVHDLTest.LanguageTests
