/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

/-!
# Port constraints, propagation and composite resolution

These designs check the bounds seen inside a child and the value seen on
either side of a conversion. Checking the resolver's input also catches
errors that leave the final bus waveform unchanged.
-/

namespace LeanVHDLTest.LanguageTests

/-- The argument subtype of the selected overload supplies the output range. -/
def outputBounds := r#"entity source is
  port (q : out bit_vector);
end entity;

architecture rtl of source is
begin
  q <= "101" after 1 ns;
  assert q'left = 7 and q'right = 5 severity failure;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  subtype word is bit_vector(7 downto 5);
  signal flag : boolean;
  function high(b : word) return boolean is
  begin
    return b(7) = '1';
  end function;
  function high(b : bit) return boolean is
  begin
    return false;
  end function;
  alias renamed is high [bit_vector return boolean];
begin
  child : entity work.source
    port map (
      renamed(q) => flag
    );

  process
  begin
    wait for 2 ns;
    assert flag severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A buffer obtains the same constraint as an output. -/
def bufferBounds := outputBounds.replace "q : out " "q : buffer "

/-- The target signal uses the opposite direction and different labels. -/
def markBounds := r#"entity source is
  port (q : out bit_vector);
end entity;

architecture rtl of source is
begin
  q <= "101" after 1 ns;
  assert q'left = 7 and q'right = 5
    report "bounds " & integer'image(q'left) & " / " & integer'image(q'right) severity failure;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  subtype word is bit_vector(7 downto 5);
  signal flag : bit_vector(1 to 3);
begin
  child : entity work.source
    port map (
      word(q) => flag
    );

  process
  begin
    wait for 2 ns;
    assert flag = "101" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Both converter profiles specify the same descending range. -/
def inoutBounds := r#"entity source is
  port (q : inout bit_vector);
end entity;

architecture rtl of source is
begin
  q <= "101" after 1 ns;
  assert q'left = 7 and q'right = 5 severity failure;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  subtype word is bit_vector(7 downto 5);
  signal flag : boolean;
  function high(b : word) return boolean is
  begin
    return b(7) = '1';
  end function;
  function bits(b : boolean) return word is
  begin
    if b then return "101"; end if;
    return "000";
  end function;
begin
  child : entity work.source
    port map (
      high(q) => bits(flag)
    );

  process
  begin
    wait for 2 ns;
    assert flag severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A constrained child isolates conversion execution from inference. -/
def fixedInout := inoutBounds.replace "inout bit_vector" "inout bit_vector(7 downto 5)"

/-- A direct return path carries the already converted value back into the port. -/
def outwardOnly := r#"entity source is
  port (q : inout bit_vector);
end entity;

architecture rtl of source is
begin
  q <= "101" after 1 ns;
  process
  begin
    wait for 2 ns;
    assert q = "010" severity failure;
    wait;
  end process;
  assert q'left = 7 and q'right = 5 severity failure;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  subtype word is bit_vector(7 downto 5);
  signal flag : word;
  function invert(b : word) return word is
  begin
    return not b;
  end function;
begin
  child : entity work.source
    port map (
      invert(q) => flag
    );

  process
  begin
    wait for 2 ns;
    assert flag = "010" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The child sees the same inverted value, but the caller receives the
original driving value when only the inward direction converts. -/
def inwardOnly :=
  outwardOnly.replace "invert(q) => flag" "q => invert(flag)"
    |>.replace "assert flag = \"010\"" "assert flag = \"101\""

/-- The caller's signal is connected for association purposes only.
Neither function may run when the child has no driving or effective value. -/
def linkageBounds := r#"entity source is
  port (q : linkage bit_vector);
end entity;

architecture rtl of source is
begin
  assert q'left = 7 and q'right = 5 severity failure;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  subtype word is bit_vector(7 downto 5);
  signal flag : boolean;
  function high(b : word) return boolean is
  begin
    assert false report "linkage transfer" severity failure;
    return b(7) = '1';
  end function;
  function bits(b : boolean) return word is
  begin
    assert false report "linkage transfer" severity failure;
    if b then return "101"; end if;
    return "000";
  end function;
begin
  child : entity work.source
    port map (
      high(q) => bits(flag)
    );

  process
  begin
    wait for 2 ns;
    assert not flag severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Check the absence of a LINKAGE driver independently of range inference. -/
def fixedLinkage := linkageBounds.replace "linkage bit_vector" "linkage bit_vector(7 downto 5)"

/-- No extra delta separates a signal conversion from its source transaction. -/
def inputBounds := r#"entity sink is
  port (d : in bit_vector);
end entity;

architecture rtl of sink is
begin
  process
  begin
    assert d'left = 7 and d'right = 5 severity failure;
    assert d = "101" severity failure;
    wait for 1 ns;
    assert d = "010" severity failure;
    report "completed";
    wait;
  end process;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  subtype word is bit_vector(7 downto 5);
  signal flag : boolean := true;
  function bits(b : boolean) return word is
  begin
    if b then return "101"; end if;
    return "010";
  end function;
begin
  flag <= false after 1 ns;
  child : entity work.sink
    port map (
      d => bits(flag)
    );
end architecture;"#

/-- A constrained input has the same initialization and update timing. -/
def fixedInput := inputBounds.replace "in bit_vector" "in bit_vector(7 downto 5)"

/-- Explicit INERTIAL introduces a separate assignment and a delta at each update. -/
def inertialInput := r#"entity sink is
  port (d : in bit_vector(7 downto 5));
end entity;

architecture rtl of sink is
begin
  process
  begin
    assert d'left = 7 and d'right = 5 severity failure;
    assert d = "000" severity failure;
    wait for 0 ns;
    assert d = "101" severity failure;
    wait for 1 ns;
    assert d = "101" severity failure;
    wait for 0 ns;
    assert d = "010" severity failure;
    report "completed";
    wait;
  end process;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  subtype word is bit_vector(7 downto 5);
  signal flag : boolean := true;
  function bits(b : boolean) return word is
  begin
    if b then return "101"; end if;
    return "010";
  end function;
begin
  flag <= false after 1 ns;
  child : entity work.sink
    port map (
      d => inertial bits(flag)
    );
end architecture;"#

/-- Each source supplies a uniform pair. Crossing the two source columns
would produce 01 and 10 instead of 00 and 11. Both yield 11 after OR. -/
def mixedSources := r#"entity source is
  generic (v : bit);
  port (q : out bit_vector(1 downto 0));
end entity;

architecture rtl of source is
begin
  q <= (others => v) after 1 ns;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  subtype pair is bit_vector(1 downto 0);
  type pairs is array (natural range <>) of pair;
  function combine(x : pairs) return pair is
  begin
    assert x'length = 2 severity failure;
    for i in x'range loop
      assert x(i)(0) = x(i)(1) report "mixed sources" severity failure;
    end loop;
    return x(0) or x(1);
  end function;
  subtype resolved_pair is combine pair;
  signal data : resolved_pair;
  function copy(b : bit) return bit is
  begin
    return b;
  end function;
begin
  a : entity work.source
    generic map (v => '0')
    port map (
      copy(q(1)) => data(1),
      q(0) => data(0)
    );
  b : entity work.source
    generic map (v => '1')
    port map (
      q(1) => data(1),
      copy(q(0)) => data(0)
    );

  process
  begin
    wait for 2 ns;
    assert data = "11" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A scalar output cannot determine the missing range of the function parameter. -/
def missingParameterBounds := inoutBounds.replace "inout" "out"
  |>.replace "=> bits(flag)" "=> flag"
  |>.replace "high(b : word)" "high(b : bit_vector)"

/-- Equal lengths in opposite directions still describe different index ranges. -/
def conflictingBounds :=
  inoutBounds.replace "function bits(b : boolean) return word"
    "subtype other is bit_vector(5 to 7);\n  function bits(b : boolean) return other"

/-- A port default supplies a value, but cannot constrain an open output. -/
def unconnectedOutput :=
  outputBounds.replace "out bit_vector)" "out bit_vector := \"101\")"
    |>.replace "renamed(q) => flag" "q => open"

/-- A missing result constraint cannot be recovered from a runtime call. -/
def missingResultBounds := inputBounds.replace "return word is" "return bit_vector is"

/-- An index inside a unary expression is not a port converter. -/
def indexedOperand := r#"entity sink is
  port (d : in bit);
end entity;

architecture rtl of sink is
begin
  process
  begin
    assert d = '0' report "initial" severity failure;
    wait for 0 ns;
    assert d = '1' report "settled" severity failure;
    report "completed";
    wait;
  end process;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  signal flags : bit_vector(0 to 1) := "00";
begin
  child : entity work.sink
    port map (
      d => not flags(0)
    );
end architecture;"#

/-- Check the same declarations through the native and optional GHDL drivers. -/
def portBoundDesigns : List (String × String) :=
  [("outputBounds", outputBounds), ("bufferBounds", bufferBounds), ("markBounds", markBounds),
   ("inoutBounds", inoutBounds), ("fixedInout", fixedInout), ("outwardOnly", outwardOnly),
   ("inwardOnly", inwardOnly), ("linkageBounds", linkageBounds), ("fixedLinkage", fixedLinkage),
   ("inputBounds", inputBounds), ("fixedInput", fixedInput), ("inertialInput", inertialInput),
   ("mixedSources", mixedSources), ("indexedOperand", indexedOperand)]

end LeanVHDLTest.LanguageTests
