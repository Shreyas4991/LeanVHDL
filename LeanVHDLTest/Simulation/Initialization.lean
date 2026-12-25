/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

/-!
# Initialization before process activation

These examples check the order of reports from initializers, lexical
storage in nested calls and subtype constraints on intermediate values.
-/

namespace LeanVHDLTest.LanguageTests

/-- Execute the same local updates in a constant initializer and in a
running process. A multidimensional array has one offset per index tuple. -/
def localUpdates := r#"entity bench is
end entity;

architecture rtl of bench is
  type matrix is array (integer range <>, integer range <>) of bit;
  function build(x : bit) return bit_vector is
    variable m : matrix(2 downto 1, 4 to 5) := ("00", "00");
    variable v : bit_vector(5 downto 0) := (others => '0');
  begin
    for i in 1 to 2 loop
      m(i, i + 3) := x;
    end loop;
    v(4 downto 3) := "10";
    v(1) := m(1, 4);
    (v(5), v(0)) := bit_vector'(m(2, 5), m(2, 4));
    return v;
  end function;
  constant initial : bit_vector := build('1');
begin
  process
    variable b : bit := '1';
  begin
    assert initial = "110010" severity failure;
    assert build(b) = initial severity failure;
    b := '0';
    assert build(b) = "010000" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- An impure initializer can read the previously elaborated signal and
the simulation time at initialization. -/
def sampleInitial := r#"entity bench is
end entity;

architecture rtl of bench is
  signal source : bit := '1';
  impure function sample return bit is
  begin
    if now = 0 ns then return source; end if;
    return '0';
  end function;
  constant initial : bit := sample;
begin
  process
  begin
    wait for 1 ns;
    assert initial = '1' and sample = '0' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Infer the return bounds of a constant initializer without issuing
its report twice. An assertion with severity NOTE permits execution. -/
def initialReports := r#"entity bench is
end entity;

architecture rtl of bench is
  function build return bit_vector is
  begin
    report "building";
    return "10";
  end function;

  function check return integer is
  begin
    assert false report "checked" severity note;
    return 2;
  end function;
  constant bits : bit_vector := build;
  constant count : integer := check;
begin
  process
  begin
    assert bits = "10" and count = bits'length severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- An INOUT element must use the index evaluated at procedure entry
even if another output changes the indexing variable before return. -/
def initializerCall := r#"entity bench is
end entity;

architecture rtl of bench is
  function encode(x : integer) return integer is
    type pair is array (0 to 1) of integer;
    variable numbers : pair := (x, x + 1);
    variable index : integer := 0;
    procedure adjust(variable n : inout integer; variable sel : inout integer) is
    begin
      sel := 1;
      n := n + 4;
      return;
    end procedure;
  begin
    adjust(numbers(index), index);
    return 100 * numbers(0) + 10 * numbers(1) + index;
  end function;
  constant result : integer := encode(3);
begin
  process
    variable n : integer := 3;
  begin
    assert result = 741 severity failure;
    assert encode(n) = result severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Both the public deferred name and its private completion denote
one object. Reading a nested package constant twice has no side effects. -/
def packageInitial := r#"package counters is
  constant seed : integer;
  function get return integer;
end package;

package body counters is
  function init return integer is
  begin
    report "seed initialized";
    return 17;
  end function;
  constant seed : integer := init;
  constant local : integer := seed + 2;
  function get return integer is
  begin
    return local;
  end function;
end package body;

use work.counters.all;

entity bench is
end entity;

architecture rtl of bench is
  function initialize return integer is
  begin
    report "register initialized";
    return seed + 1;
  end function;
  package registers is
    constant count : integer := initialize;
  end package;
begin
  process
  begin
    assert seed = 17 and get = 19 severity failure;
    assert registers.count = 18 and registers.count = 18 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The upper endpoint is valid in a function called during elaboration.
The surrounding constant deliberately has the wider INTEGER subtype. -/
def boundControl := r#"entity bench is
  generic (n : integer := 4);
end entity;

architecture rtl of bench is
  subtype small is integer range 0 to 4;
  function f(x : integer) return integer is
    variable k : small := 0;
  begin
    k := x;
    return k;
  end function;
  constant result : integer := f(n);
begin
  process
  begin
    assert result = n severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Keep each failing check in its own design. The value comes from a
generic to force evaluation after analysis, before process activation. -/
def invalidCallRanges : List (String × String) :=
  let store := boundControl.replace "n : integer := 4" "n : integer := 5"
  let wide := store.replace "k : small" "k : integer"
  [("localBound", store),
   ("formalBound", wide.replace "x : integer" "x : small"),
   ("resultBound", wide.replace "return integer" "return small"),
   ("variableBound", (store.replace "small := 0" "small := x").replace "k := x;" "k := 0;"),
   ("qualifiedBound", wide.replace "k := x;" "k := small'(x);")]

/-- The same function runs in a constant initializer and in a process.
Aliases share a designated variable. An unconstrained access type retains
the allocated array bounds when selecting a descending slice. -/
def heapInitial := r#"entity bench is
end entity;

architecture rtl of bench is
  type int_ptr is access integer;
  subtype word is bit_vector(4 downto 1);
  type vec_ptr is access bit_vector;
  impure function build return integer is
    variable p : int_ptr := new integer'(4);
    variable alias_p : int_ptr := p;
    variable q : vec_ptr := new word'(others => '0');
    procedure increment(variable x : inout integer) is
    begin
      x := x + 1;
    end procedure;
    variable result : integer;
  begin
    increment(p.all);
    q.all(3 downto 2) := "11";
    assert alias_p.all = 5 severity failure;
    assert q.all'left = 4 and q.all'right = 1 severity failure;
    assert q.all = "0110" severity failure;
    result := alias_p.all;
    deallocate(p);
    deallocate(q);
    assert p = null and q = null severity failure;
    deallocate(p);
    return result;
  end function;
  constant ready : integer := build;
begin
  process
  begin
    assert ready = 5 severity failure;
    assert build = ready severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Root and child defaults run in their own instances. An explicit
generic actual runs in the caller before the child port default. -/
def interfaceInitial := r#"package helper is
  function marked(n : integer) return integer;
end package;

package body helper is
  function marked(n : integer) return integer is
  begin
    report integer'image(n);
    return n;
  end function;
end package body;

use work.helper.all;

entity child is
  generic (n : integer := marked(2));
  port (q : out integer := marked(n + 10));
end entity;

architecture rtl of child is
begin
end architecture;

use work.helper.all;

entity bench is
  generic (start : integer := marked(1));
end entity;

architecture rtl of bench is
  signal a, b : integer;
begin
  first : entity work.child port map (a);
  second : entity work.child generic map (marked(start + 2)) port map (b);

  process
  begin
    wait for 1 ns;
    assert a = 12 and b = 13 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Use the same three observations to check direct, nested and borrowed
receivers. The two counters share their implementation and private IDs. -/
private def counterBench (declarations prepare : String) : String :=
  r#"entity bench is
end entity;

architecture rtl of bench is
  type counter is protected
    procedure add(n : integer);
    impure function next_value return integer;
    impure function value return integer;
  end protected counter;

  type counter is protected body
    variable total : integer := 0;
    variable baseline : integer := total;
    procedure add(n : integer) is
    begin
      total := total + n;
    end procedure;
    impure function next_value return integer is
    begin
      add(1);
      return total - baseline;
    end function;
    impure function value return integer is
    begin
      return total - baseline;
    end function;
  end protected body counter;

"# ++ declarations ++ prepare ++ r#"
  constant first : integer := a.next_value;
  constant second : integer := prepare;
  constant third : integer := a.next_value;
begin
  process
  begin
    assert first = 1 and second = 7 and third = 8 severity failure;
    assert a.value = 8 and b.value = 5 severity failure;
    b.add(2);
    assert b.value = 7 and a.value = 8 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The second field reads the first during initialization. Updating the
first field must preserve the identity and position of both fields. -/
private def sharedCounters := "  shared variable a, b : counter;\n"

/-- Read one counter while preparing the argument for the other. -/
private def prepareCounters := r#"  impure function prepare return integer is
  begin
    b.add(5);
    a.add(b.value);
    return a.next_value;
  end function;"#

/-- Calls during elaboration affect subsequent constants and the first process. -/
def protectedInitial := counterBench sharedCounters prepareCounters

/-- The wrapper forwards each call to a private counter. Both outer
objects must recover their own child when simulation starts. -/
def nestedReceiver := counterBench r#"  type wrapper is protected
    procedure add(n : integer);
    impure function next_value return integer;
    impure function value return integer;
  end protected wrapper;

  type wrapper is protected body
    variable inner : counter;
    procedure add(n : integer) is
    begin
      inner.add(n);
    end procedure;
    impure function next_value return integer is
    begin
      return inner.next_value;
    end function;
    impure function value return integer is
    begin
      return inner.value;
    end function;
  end protected body wrapper;

  shared variable a, b : wrapper;
"# prepareCounters

/-- One procedure borrows both a fresh local and each of the two shared
objects. The changes must reach the actual receiver without copy-out. -/
def borrowedReceiver := counterBench sharedCounters r#"  procedure bump(variable target : inout counter; amount : integer) is
  begin
    target.add(amount);
  end procedure;
  impure function prepare return integer is
    variable local : counter;
  begin
    bump(local, 5);
    bump(b, local.value);
    bump(a, b.value);
    return a.next_value;
  end function;"#

/-- A private alias retains the address allocated by the first declaration.
Process initialization must allocate its new integer at a different address. -/
def protectedHeap := r#"entity bench is
end entity;

architecture rtl of bench is
  type int_ptr is access integer;
  type counter is protected
    impure function advance return integer;
  end protected counter;

  type counter is protected body
    variable p : int_ptr := new integer'(10);
    variable alias_p : int_ptr := p;
    impure function advance return integer is
    begin
      p.all := p.all + 1;
      return alias_p.all;
    end function;
  end protected body counter;

  shared variable a : counter;
  constant first : integer := a.advance;
  constant second : integer := a.advance;
begin
  process
    variable fresh : int_ptr := new integer'(99);
  begin
    assert first = 11 and second = 12 severity failure;
    assert a.advance = 13 severity failure;
    assert fresh.all = 99 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A borrowed file and a shared file refer to one cursor. The process
continues after the record consumed during constant initialization. -/
def fileInitial := r#"entity bench is
end entity;

architecture rtl of bench is
  type numbers is file of integer;
  file f : numbers open write_mode is "data.bin";
  impure function seed return integer is
    variable n : integer;
    procedure emit(file dest : numbers; item : integer) is
    begin
      write(dest, item);
    end procedure;
  begin
    emit(f, 11);
    emit(f, 23);
    file_close(f);
    file_open(f, "data.bin", read_mode);
    read(f, n);
    return n;
  end function;
  constant first : integer := seed;
begin
  process
    variable x : integer;
  begin
    assert first = 11 and not endfile(f) severity failure;
    read(f, x);
    assert x = 23 and endfile(f) severity failure;
    file_close(f);
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The private cursor survives a method return and the transition from
the elaborator to the first process activation. -/
def privateFile := r#"entity bench is
end entity;

architecture rtl of bench is
  type numbers is file of integer;
  type reader is protected
    impure function take return integer;
  end protected reader;

  type reader is protected body
    file f : numbers;
    variable ready : boolean := false;
    impure function take return integer is
      variable n : integer;
    begin
      if not ready then
        file_open(f, "private.bin", write_mode);
        write(f, 11);
        write(f, 23);
        file_close(f);
        file_open(f, "private.bin", read_mode);
        ready := true;
      end if;
      read(f, n);
      return n;
    end function;
  end protected body reader;

  shared variable a : reader;
  constant first : integer := a.take;
begin
  process
    variable x : integer;
  begin
    assert first = 11 severity failure;
    x := a.take;
    assert x = 23 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The caller supplies both records, with no preceding write in VHDL. -/
def suppliedRecords := r#"entity bench is
end entity;

architecture rtl of bench is
  type numbers is file of integer;
  file f : numbers open read_mode is "samples";
  impure function seed return integer is
    variable n : integer;
  begin
    read(f, n);
    return n;
  end function;
  constant first : integer := seed;
begin
  process
    variable x : integer;
  begin
    assert first = 11 and not endfile(f) severity failure;
    read(f, x);
    assert x = 23 and endfile(f) severity failure;
    file_close(f);
    report "completed";
    wait;
  end process;
end architecture;"#

/-- WRITE constructs two LINEs in the initializer. The first READ with GOOD
leaves a suffix for a second READ. The process consumes the next record. -/
def textInitial := r#"use std.textio.all;

entity bench is
end entity;

architecture rtl of bench is
  file f : text;
  impure function load return integer is
    variable l : line;
    variable n : integer;
    variable good : boolean;
  begin
    file_open(f, "words.txt", write_mode);
    write(l, 11);
    write(l, string'(" 23"));
    writeline(f, l);
    write(l, 37);
    writeline(f, l);
    file_close(f);
    file_open(f, "words.txt", read_mode);
    readline(f, l);
    read(l, n, good);
    assert good and n = 11 and l.all = " 23" severity failure;
    read(l, n);
    return n;
  end function;
  constant first : integer := load;
begin
  process
    variable l : line;
    variable n : integer;
  begin
    assert first = 23 severity failure;
    readline(f, l);
    read(l, n);
    assert n = 37 and endfile(f) severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A failed integer READ with GOOD leaves all characters available.
The next READ must still see the leading letter. -/
def failedField := r#"use std.textio.all;

entity bench is
end entity;

architecture rtl of bench is
  impure function from_line return integer is
    variable l : line;
    variable n : integer;
    variable good : boolean;
    variable c : character;
  begin
    write(l, string'("Z 42"));
    read(l, n, good);
    assert not good and l.all = "Z 42" severity failure;
    read(l, c);
    read(l, n);
    assert c = 'Z' severity failure;
    return n;
  end function;
  constant got : integer := from_line;
begin
  process
  begin
    assert got = 42 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Close the file on both sides of a report. A stopped run must see
only the first record, even when a later run reuses the same design. -/
def cutoffFile := r#"use std.textio.all;

entity bench is
end entity;

architecture rtl of bench is
  file f : text;
  impure function load return integer is
    variable l : line;
  begin
    file_open(f, "words.txt", write_mode);
    write(l, 11);
    writeline(f, l);
    file_close(f);
    report "stop here" severity failure;
    file_open(f, "words.txt", append_mode);
    write(l, 37);
    writeline(f, l);
    file_close(f);
    return 23;
  end function;
  constant first : integer := load;
begin
  assert first = 23 severity failure;
end architecture;"#

end LeanVHDLTest.LanguageTests
