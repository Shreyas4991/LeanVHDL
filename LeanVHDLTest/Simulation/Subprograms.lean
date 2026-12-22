/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Simulation.Composite

/-!
# Generic interfaces, parameter associations and process effects

Each bench checks a language rule with an assertion or a source diagnostic.
The native and differential runners consume the same VHDL sources.
-/

namespace LeanVHDLTest.SubprogramTests

open LeanVHDL Composite

/-- Select one of two generic declarations by its original profile. -/
private def pickCase : Case :=
  {label := "pick", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  function pick generic (k : integer) parameter (x : integer) return integer is
  begin
    return k + x;
  end function;

  function pick generic (k : integer) parameter (x : bit) return bit is
  begin
    return x;
  end function;

  function plus is new pick [integer return integer] generic map (3);
begin
  process
  begin
    assert plus(4) = 7 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Check a return expression even when the template has no instances. -/
private def badunusedCase : Case :=
  {label := "badunused", expected := .reject "numeric literal needs a numeric type", source := "entity bench is
end entity;

architecture sim of bench is
  function ident generic (type t) parameter (x : t) return t is
  begin
    return 3;
  end function;
begin
  process
  begin
    null;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Select an interface type through the uninstantiated function. -/
private def markCase : Case :=
  {label := "mark", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  function ident generic (type t) parameter (x : t) return t is
  begin
    return x;
  end function;

  function plus is new ident [ident.t return ident.t] generic map (integer);
begin
  process
  begin
    assert plus(4) = 4 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Keep a component wrapper when binding the matching entity by name. -/
private def componentCase : Case :=
  {label := "component", expected := .complete, source := "entity forward is
  generic (type t);
  port (i : in t; o : out t);
end entity;

architecture rtl of forward is
begin
  o <= i;
end architecture;

entity bench is
end entity;

architecture sim of bench is
  component forward is
    generic (type t);
    port (i : in t; o : out t);
  end component;
  signal x : bit := '1';
  signal y : bit;
begin
  u : forward generic map (t => bit) port map (x, y);

  process
  begin
    wait for 1 ns;
    assert y = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Resolve a differently named entity in a configuration specification. -/
private def bindingCase : Case :=
  {label := "binding", expected := .complete, source := "entity forward is
  generic (type t);
  port (i : in t; o : out t);
end entity;

architecture rtl of forward is
begin
  o <= i;
end architecture;

entity bench is
end entity;

architecture sim of bench is
  component child is
    generic (type t);
    port (i : in t; o : out t);
  end component;
  signal x : bit := '1';
  signal y : bit;
  for u : child use entity work.forward(rtl);
begin
  u : child generic map (t => bit) port map (x, y);

  process
  begin
    wait for 1 ns;
    assert y = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Check ports after binding the component’s type parameter. -/
private def wrongtypeCase : Case :=
  {label := "wrongtype", expected := .reject "expected type", source := "entity forward is
  generic (type t);
  port (i : in t; o : out t);
end entity;

architecture rtl of forward is
begin
  o <= i;
end architecture;

entity bench is
end entity;

architecture sim of bench is
  component forward is
    generic (type t);
    port (i : in t; o : out t);
  end component;
  signal x : bit := '1';
  signal y : bit;
begin
  u : forward generic map (t => integer) port map (x, y);

  process
  begin
    wait for 1 ns;
    assert y = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Associate signal leaves in reverse order and retain a delayed transaction. -/
private def signalpartsCase : Case :=
  {label := "signalparts", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  signal x, y : bit := '0';
  procedure drive(signal p : out bit_vector(1 downto 0)) is
  begin
    p <= \"10\" after 1 ns;
  end procedure;
begin
  process
  begin
    drive(p(0) => x, p(1) => y);
    wait for 2 ns;
    assert x = '0' and y = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Associate nested fields out of declaration order. -/
private def pairpartsCase : Case :=
  {label := "pairparts", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  type pair is record
    a, b : integer;
  end record;
  type nested is record
    p : pair;
    c : integer;
  end record;

  function result(n : nested) return integer is
  begin
    return 100 * n.p.a + 10 * n.p.b + n.c;
  end function;
begin
  process
  begin
    assert result(n.p.b => 2, n.p.a => 1, n.c => 3) = 123 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Convert a variable in both directions across a suspension. -/
private def outputCase : Case :=
  {label := "output", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  function scale(i : integer) return real is
  begin
    return real(i * 2);
  end function;

  procedure change(x : inout integer) is
  begin
    wait for 1 ns;
    x := x + 1;
  end procedure;
begin
  process
    variable value : real := 3.0;
  begin
    change(scale(x) => integer(value));
    assert value = 8.0 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Apply a type mark to an output after the procedure returns. -/
private def outtypeCase : Case :=
  {label := "outtype", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  procedure change(x : out integer) is
  begin
    x := 11;
  end procedure;
begin
  process
    variable value : real := 3.0;
  begin
    change(real(x) => value);
    assert value = 11.0 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Reject a conversion between unrelated scalar types. -/
private def wrongoutCase : Case :=
  {label := "wrongout", expected := .reject "matching formal conversion", source := "entity bench is
end entity;

architecture sim of bench is
  procedure change(x : out integer) is
  begin
    x := 11;
  end procedure;
begin
  process
    variable value : bit;
  begin
    change(bit(x) => value);
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Gather and scatter a matrix in reverse order. -/
private def matrixCase : Case :=
  {label := "matrix", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  type grid is array (1 to 2, 1 to 2) of integer;

  procedure reorder(m : inout grid) is
  begin
    assert m = ((4, 3), (2, 1)) severity failure;
    m := ((9, 8), (7, 6));
  end procedure;
begin
  process
    variable v : grid := ((1, 2), (3, 4));
  begin
    reorder(m(1, 1) => v(2, 2), m(1, 2) => v(2, 1),
            m(2, 1) => v(1, 2), m(2, 2) => v(1, 1));
    assert v = ((6, 7), (8, 9)) severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Retain a delayed transaction scheduled while evaluating another assignment. -/
private def nestedwriteCase : Case :=
  {label := "nestedwrite", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  signal x, y : bit := '0';
begin
  process
    impure function drive return bit is
    begin
      x <= '1' after 1 ns;
      return '1';
    end function;
  begin
    y <= drive;
    assert x = '0' and y = '0' severity failure;
    wait for 2 ns;
    assert x = '1' and y = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Reject a hidden signal read in another design unit under process(all). -/
private def externalreadCase : Case :=
  {label := "externalread", expected := .reject "nonformal signal", source := "package state is
  signal x : bit;
  impure function read_input return bit;
end package;

package body state is
  impure function read_input return bit is
  begin
    return x;
  end function;
end package body;

entity bench is
end entity;

architecture sim of bench is
  signal y : bit;
begin
  process(all)
  begin
    y <= work.state.read_input;
  end process;

  process
  begin
    null;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Distinguish repeated indexing from a multidimensional array. -/
private def arrayrowsCase : Case :=
  {label := "arrayrows", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  type row is array (1 to 2) of integer;
  type grid is array (1 to 2) of row;

  procedure reorder(m : inout grid) is
  begin
    assert m = ((4, 3), (2, 1)) severity failure;
    m := ((9, 8), (7, 6));
  end procedure;
begin
  process
    variable v : grid := ((1, 2), (3, 4));
  begin
    reorder(m(1)(1) => v(2)(2), m(1)(2) => v(2)(1),
            m(2)(1) => v(1)(2), m(2)(2) => v(1)(1));
    assert v = ((6, 7), (8, 9)) severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Read the same package signal through two entity instances. -/
private def pkgsharedCase : Case :=
  {label := "pkgshared", expected := .complete, source := "package bus_pkg is
  signal data : bit;
end package;

entity child is
end entity;

architecture rtl of child is
begin
  work.bus_pkg.data <= '1' after 1 ns;
end architecture;

entity bench is
end entity;

architecture sim of bench is
  signal x : bit;
begin
  u : entity work.child(rtl);
  x <= work.bus_pkg.data;

  process
  begin
    wait for 2 ns;
    assert x = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Qualify package storage within an architecture. -/
private def localpkgCase : Case :=
  {label := "localpkg", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  package local is
    signal data : bit;
  end package;
begin
  local.data <= '1' after 1 ns;

  process
  begin
    wait for 2 ns;
    assert local.data = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Reject a signal assignment with no containing process or formal driver. -/
private def writenonlocalCase : Case :=
  {label := "writenonlocal", expected := .reject "requires a formal parameter", source := "entity bench is
end entity;

architecture sim of bench is
  signal x : bit;
  impure function go return bit is
  begin
    x <= '1';
    return '0';
  end function;
begin
  process
  begin
    assert go = '0' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Wake a process on a signal read only inside an impure function. -/
private def impuresenseCase : Case :=
  {label := "impuresense", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  signal x, y : bit;
  impure function go return bit is
  begin
    return x;
  end function;
begin
  process(all)
  begin
    y <= go;
  end process;

  process
  begin
    x <= '1';
    wait for 1 ns;
    assert y = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Validate an unused generic package body against its interface type. -/
private def unusedpkgCase : Case :=
  {label := "unusedpkg", expected := .reject "numeric literal needs a numeric type", source := "entity bench is
end entity;

architecture sim of bench is
  package local is
    generic (type t);
    function value(x : t) return t;
  end package;

  package body local is
    function value(x : t) return t is
    begin
      return 2;
    end function;
  end package body;
begin
  process
  begin
    null;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Reject a shift of the formal indices even when lengths agree. -/
private def badformalidxCase : Case :=
  {label := "badformalidx", expected := .reject "outside expected bounds", source := "entity bench is
end entity;

architecture sim of bench is
  procedure input(p : in bit_vector(1 downto 0)) is
  begin
    null;
  end procedure;
begin
  process
  begin
    input(p(2) => '1', p(1) => '0');
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Check a constrained package map whose actual is computed by a function. -/
private def funcmapCase : Case :=
  {label := "funcmap", expected := .complete, source := "package base is
  generic (n : integer);
  constant x : integer := n;
end package;

package wrapper is
  generic (n : integer; package p is new work.base generic map (n));
  constant y : integer := p.x + 1;
end package;

entity bench is
end entity;

architecture sim of bench is
  function twice(x : integer) return integer is
  begin
    return x + x;
  end function;

  package actual is new work.base generic map (twice(21));
  package instance_a is new work.wrapper generic map (42, actual);
begin
  process
  begin
    assert instance_a.y = 43 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Compare the evaluated package values when they disagree. -/
private def wrongfuncmapCase : Case :=
  {label := "wrongfuncmap", expected := .initialization "does not match the interface package generic map", source := "package base is
  generic (n : integer);
  constant x : integer := n;
end package;

package wrapper is
  generic (n : integer; package p is new work.base generic map (n));
  constant y : integer := p.x + 1;
end package;

entity bench is
end entity;

architecture sim of bench is
  function twice(x : integer) return integer is
  begin
    return x + x;
  end function;

  package actual is new work.base generic map (twice(20));
  package instance_a is new work.wrapper generic map (42, actual);
begin
  process
  begin
    null;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Prevent selection from a template before instantiation. -/
private def rawpkgCase : Case :=
  {label := "rawpkg", expected := .reject "uninstantiated package", source := "package base is
  generic (n : integer);
  constant x : integer := n;
end package;

entity bench is
end entity;

architecture sim of bench is
begin
  process
  begin
    assert work.base.x = 2 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Reject a use clause that exposes the declarations of a template. -/
private def rawuseCase : Case :=
  {label := "rawuse", expected := .reject "uninstantiated package", source := "package base is
  generic (n : integer);
  constant x : integer := n;
end package;

use work.base.all;

entity bench is
end entity;

architecture sim of bench is
begin
  process
  begin
    null;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Observe an implicit signal first mentioned after a recursive call. -/
private def recurattrCase : Case :=
  {label := "recurattr", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  signal x : bit;
begin
  process
    impure function sample(n : natural) return boolean is
    begin
      if n > 0 then
        return sample(n - 1);
      end if;
      return x'stable(1 ns);
    end function;
  begin
    assert sample(2) severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Retain the new signal aliases when a recursive procedure swaps its parameters. -/
private def swappedCase : Case :=
  {label := "swapped", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  signal x, y : bit := '0';

  procedure pulse(signal a, b : out bit; n : natural) is
  begin
    if n = 0 then
      a <= '1';
    else
      pulse(b, a, n - 1);
    end if;
  end procedure;
begin
  process
  begin
    pulse(x, y, 1);
    wait for 1 ns;
    assert x = '0' and y = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Apply a generic map written in the package header. -/
private def mappedpkgCase : Case :=
  {label := "mappedpkg", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  package local is
    generic (type t; n : t);
    generic map (integer, 4);
    constant k : t := n;
  end package;
begin
  process
  begin
    assert local.k = 4 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Use a function whose header supplies its own type binding. -/
private def mappedfuncCase : Case :=
  {label := "mappedfunc", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  function ident generic (type t) generic map (integer) parameter (x : t) return t is
  begin
    return x;
  end function;
begin
  process
  begin
    assert ident(4) = 4 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Bind the block’s type before associating its ports. -/
private def mappedblockCase : Case :=
  {label := "mappedblock", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  signal x : bit := '1';
  signal y : bit;
begin
  b : block
    generic (type t);
    generic map (bit);
    port (i : in t; o : out t);
    port map (x, y);
  begin
    o <= i;
  end block;

  process
  begin
    wait for 1 ns;
    assert y = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Resolve a binding indication in the concrete component interface. -/
private def compmapCase : Case :=
  {label := "compmap", expected := .complete, source := "entity forward is
  generic (type t);
  port (i : in t; o : out t);
end entity;

architecture rtl of forward is
begin
  o <= i;
end architecture;

entity bench is
end entity;

architecture sim of bench is
  component child is
    generic (type t);
    port (i : in t; o : out t);
  end component;
  signal x : bit := '1';
  signal y : bit;
  for u : child use entity work.forward(rtl)
    generic map (t => t) port map (i => i, o => o);
begin
  u : child generic map (t => bit) port map (x, y);

  process
  begin
    wait for 1 ns;
    assert y = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Bind a dependent constant and an independent width in one entity instance. -/
private def seededCase : Case :=
  {label := "seeded", expected := .complete, source := "entity seeded is
  generic (type t; seed : t; width : positive := 1);
end entity;

architecture sim of seeded is
  signal value : t := seed;
begin
  process
  begin
    assert value = seed and width = 3 severity failure;
    wait;
  end process;
end architecture;

entity bench is
end entity;

architecture sim of bench is
begin
  dut : entity work.seeded(sim) generic map (t => bit, seed => '1', width => 3);

  process
  begin
    wait for 1 ns;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Use the default both when the argument is omitted and when it is open. -/
private def inputdefaultCase : Case :=
  {label := "inputdefault", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  procedure copy_value(variable dest : out integer; variable src : in integer := 5) is
  begin
    dest := src;
  end procedure;
begin
  process
    variable v : integer := 0;
  begin
    copy_value(v);
    assert v = 5 severity failure;
    v := 0;
    copy_value(v, open);
    assert v = 5 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Require an actual variable when an explicit argument is present. -/
private def badinputCase : Case :=
  {label := "badinput", expected := .reject "signal/output formal needs an object name", source := "entity bench is
end entity;

architecture sim of bench is
  procedure check(variable src : in integer := 5) is
  begin
    null;
  end procedure;
begin
  process
  begin
    check(5);
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Reject a default on an output even when no caller uses the procedure. -/
private def baddefaultCase : Case :=
  {label := "baddefault", expected := .reject "only input constants and variables", source := "entity bench is
end entity;

architecture sim of bench is
  procedure update(variable dest : out integer := 0) is
  begin
    dest := 1;
  end procedure;
begin
  process
  begin
    null;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Read STANDARD.NOW at initialization and again after suspension. -/
private def defaultnowCase : Case :=
  {label := "defaultnow", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  signal s : bit := '0';
begin
  process
    variable t : time := now;
  begin
    assert t = 0 ns severity failure;
    wait for 2 ns;
    assert now - t = 2 ns severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Use both range bounds to select the only common enumeration type. -/
private def rangecontextCase : Case :=
  {label := "rangecontext", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  type t1 is (a, b);
  type t2 is (b, c);
  type t3 is (c, d);
begin
  process
    variable count : integer := 0;
  begin
    for i in c downto b loop
      count := count + 1;
    end loop;
    assert count = 2 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Keep the range ambiguous when both types contain both literals. -/
private def badrangeCase : Case :=
  {label := "badrange", expected := .reject "more specific type context",
   expectedCode := some .ambiguous, source := "entity bench is
end entity;

architecture sim of bench is
  type t1 is (a, b, c);
  type t2 is (b, c);
begin
  process
  begin
    for i in c downto b loop
      null;
    end loop;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- A missing default binding and an explicit OPEN both leave the caller's signal alone.
The same-named entity drives zero if elaboration incorrectly falls back to it. -/
private def unboundCase (explicitOpen : Bool) : Case :=
  let label := if explicitOpen then "explicitOpen" else "missingBinding"
  let name := if explicitOpen then "cell" else "missing"
  let binding := if explicitOpen then "for u : cell use open;" else ""
  {label, expected := .complete, source := s!"entity cell is
  port (q : out bit);
end entity;

architecture rtl of cell is
begin
  q <= '0';
end architecture;

entity bench is
end entity;

architecture sim of bench is
  component {name} is
    port (q : out bit);
  end component;
  {binding}
  signal q : bit := '1';
begin
  u : {name} port map (q);

  process
  begin
    wait for 1 ns;
    assert q = '1' report \"unbound output changed q to zero\" severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Run every bench in both suites, with identical labels and expected outcomes. -/
def cases : List Case := [
  pickCase, badunusedCase, markCase, componentCase,
  bindingCase, wrongtypeCase, signalpartsCase, pairpartsCase,
  outputCase, outtypeCase, wrongoutCase, matrixCase,
  nestedwriteCase, externalreadCase, arrayrowsCase, pkgsharedCase,
  localpkgCase, writenonlocalCase, impuresenseCase, unusedpkgCase,
  badformalidxCase, funcmapCase, wrongfuncmapCase, rawpkgCase,
  rawuseCase, recurattrCase, swappedCase, mappedpkgCase,
  mappedfuncCase, mappedblockCase, compmapCase, seededCase,
  inputdefaultCase, badinputCase, baddefaultCase, defaultnowCase,
  rangecontextCase, badrangeCase, unboundCase true, unboundCase false]

/-- Check the configured call limit independently of the instruction budget. -/
private def checkLimit (test : Case) (limits : Simulation.Limits) (expected : String) : IO Unit := do
  let file ← IO.ofExcept (ResolvedCore.SourceFile.ofText "limits.vhdl" test.source)
  let program ← IO.ofExcept ((ResolvedCore.Semantic.Concurrent.analyzeFiles [file]).mapError reprStr)
  let design ← IO.ofExcept ((ResolvedCore.Semantic.Concurrent.elaborateProgram program
    {entity := "bench"}).mapError reprStr)
  let .error errors := Simulation.run design limits
    | throw (IO.userError s!"{test.label} escaped the configured call limit")
  unless errors.any (fun e => e.code == .executionLimit && e.origin.span.isSome &&
      e.message.contains expected) do
    throw (IO.userError s!"{test.label} produced the wrong diagnostic {repr errors}")

/-- Exercise source semantics and independent function and procedure limits. -/
def run : IO Unit := do
  cases.forM check
  checkLimit nestedwriteCase {maxFunctionDepth := 0} "function call depth"
  checkLimit matrixCase {maxProcedureDepth := 0} "procedure call depth"
  IO.println s!"Passed {cases.length} subprogram and package cases."

end LeanVHDLTest.SubprogramTests
