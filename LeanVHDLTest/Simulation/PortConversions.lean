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

end LeanVHDLTest.LanguageTests
