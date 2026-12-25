/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Simulation.GenericTypes

/-!
# Generic declarations and subprogram execution

These paired benches check the results of specialization, overloaded calls,
captured variables, recursive frames and converted ports. Each positive
bench reports completion only after checking its own result.
-/

namespace LeanVHDLTest.GenericTests

open LeanVHDL Composite

/-- Instantiate the same body twice with independent constants. -/
private def pkgCase : Case :=
  {label := "pkg", expected := .complete, source := "package scale is
  generic (n : integer := 2);
  function apply(x : integer) return integer;
end package;

package body scale is
  function apply(x : integer) return integer is
  begin
    return n * x;
  end function;
end package body;

entity bench is
end entity;

architecture sim of bench is
  package a is new work.scale generic map (3);
  package b is new work.scale generic map (n => 5);
begin
  process
  begin
    assert a.apply(4) = 12 and b.apply(4) = 20 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Use distinct nominal types and overloaded operator actuals. -/
private def typesCase : Case :=
  {label := "types", expected := .complete, source := "package ops is
  generic (type t; k : t; function f(x, y : t) return t);
  function apply(x : t) return t;
end package;

package body ops is
  function apply(x : t) return t is
  begin
    return f(x, k);
  end function;
end package body;

entity bench is
end entity;

architecture sim of bench is
  package a is new work.ops generic map (integer, 4, \"+\");
  package b is new work.ops generic map (bit, '1', \"xor\");
begin
  process
  begin
    assert a.apply(3) = 7 and b.apply('1') = '0' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Overload two specializations under one designator. -/
private def subCase : Case :=
  {label := "sub", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  function ident generic (type t) parameter (x : t) return t is
  begin
    return x;
  end function;
  function same is new ident generic map (integer);
  function same is new ident generic map (bit);
begin
  process
  begin
    assert same(7) = 7 and same('1') = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Retain the parameter of every active function frame. -/
private def recCase : Case :=
  {label := "rec", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  function fact(n : natural) return positive is
  begin
    if n = 0 then return 1; end if;
    return n * fact(n - 1);
  end function;
begin
  process
  begin
    assert fact(6) = 720 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Select an element of a parameterless function result. -/
private def indexCase : Case :=
  {label := "index", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  function bits return bit_vector is
  begin
    return bit_vector'(\"101\");
  end function;
begin
  process
  begin
    assert bits(1) = '0' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Use a formal package to access the actual instance’s constants. -/
private def pkgformalCase : Case :=
  {label := "pkgformal", expected := .complete, source := "package base is
  generic (n : integer);
  constant x : integer := n;
end package;

package actual is new work.base generic map (41);

package wrapper is
  generic (package p is new work.base generic map (<>));
  constant y : integer := p.x + 1;
end package;

package derived is new work.wrapper generic map (work.actual);

entity bench is
end entity;

architecture sim of bench is
begin
  process
  begin
    assert work.derived.y = 42 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Keep the actual instance fixed and vary the constraint on the package formal. -/
private def packageConstraint (label mapping : String) (expected := Outcome.complete) : Case :=
  let source := pkgformalCase.source.replace "(n : integer)" "(n : integer := 41)"
  {label, expected, source := source.replace "(<>)" ("(" ++ mapping ++ ")")}

/-- Retain a captured variable across calls and a wait. -/
private def impureCase : Case :=
  {label := "impure", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
begin
  process
    variable n : integer := 0;
    impure function next_value return integer is
    begin
      n := n + 1;
      return n;
    end function;
    variable k : integer;
  begin
    k := next_value;
    assert k = 1 and n = 1 severity failure;
    wait for 1 ns;
    k := next_value;
    assert n = 2 and k = 2 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Copy results back through four suspended recursive frames. -/
private def procedureCase : Case :=
  {label := "procedure", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  procedure add_to(variable x : inout integer; n : natural) is
  begin
    if n > 0 then
      add_to(x, n - 1);
      x := x + n;
      wait for 1 ns;
    end if;
  end procedure;
begin
  process
    variable x : integer := 3;
  begin
    add_to(x, 4);
    assert x = 13 and now = 4 ns severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Bind the port type before analyzing the assignment. -/
private def genericentityCase : Case :=
  {label := "genericentity", expected := .complete, source := "entity forward is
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
  signal x : bit := '1';
  signal y : bit;
begin
  u : entity work.forward(rtl) generic map (bit) port map (x, y);

  process
  begin
    wait for 1 ns;
    assert y = '1' severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Propagate the two directions of an inout conversion. -/
private def conversionsCase : Case :=
  {label := "conversions", expected := .complete, source := "entity producer is
  port (q : inout integer := 3);
end entity;

architecture rtl of producer is
begin
  q <= 0 after 2 ns;
end architecture;

entity bench is
end entity;

architecture sim of bench is
  signal x : boolean;
  function to_flag(i : integer) return boolean is
  begin
    return i = 3;
  end function;
  function to_code(b : boolean) return integer is
  begin
    if b then return 3; end if;
    return 0;
  end function;
begin
  u : entity work.producer port map (to_flag(q) => to_code(x));

  process
  begin
    wait for 1 ns;
    assert x severity failure;
    wait for 2 ns;
    assert not x severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Complete a deferred constant in a nested package body. -/
private def deferredCase : Case :=
  {label := "deferred", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  package local is
    constant value : natural;
  end package;

  package body local is
    constant base : integer := 6;
    constant value : natural := base * 7;
  end package body;
begin
  process
  begin
    assert local.value = 42 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Evaluate an omitted default using an earlier actual. -/
private def defaultsCase : Case :=
  {label := "defaults", expected := .complete, source := "package settings is
  generic (n : integer := 7; m : integer := n + 1);
  constant k : integer := m + n;
end package;

entity bench is
end entity;

architecture sim of bench is
  package a is new work.settings generic map (n => open);
  package b is new work.settings generic map (4, 1);
begin
  process
  begin
    assert a.k = 15 and b.k = 5 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Look up a boxed function by its formal designator. -/
private def boxCase : Case :=
  {label := "box", expected := .complete, source := "package caller is
  generic (function double(x : integer) return integer is <>);
  constant k : integer := double(9);
end package;

entity bench is
end entity;

architecture sim of bench is
  function double(x : integer) return integer is
  begin
    return x + x;
  end function;
  package p is new work.caller;
begin
  process
  begin
    assert p.k = 18 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Specialize a procedure that writes through its parameter. -/
private def subprocCase : Case :=
  {label := "subproc", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  procedure copy generic (type t) parameter (v : out t; x : t) is
  begin
    v := x;
  end procedure;
  procedure put is new copy generic map (integer);
begin
  process
    variable n : integer := 0;
  begin
    put(n, 17);
    assert n = 17 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Reject an overloaded operator with the wrong profile. -/
private def wrongprofileCase : Case :=
  {label := "wrongprofile", expected := .reject "no matching generic subprogram actual", source := "package ops is
  generic (type t; k : t; function f(x, y : t) return t);
  function apply(x : t) return t;
end package;

package body ops is
  function apply(x : t) return t is
  begin
    return f(x, k);
  end function;
end package body;

entity bench is
end entity;

architecture sim of bench is
  package p is new work.ops generic map (integer, 1, \"and\");
begin
  process
  begin
    null;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Require the identity of the template named by an interface package. -/
private def mismatchpkgCase : Case :=
  {label := "mismatchpkg", expected := .reject "not an instance of the required template", source := "package base is
  generic (n : integer);
  constant x : integer := n;
end package;

package other is
  generic (n : integer);
end package;

package actual is new work.other generic map (41);

package wrapper is
  generic (package p is new work.base generic map (<>));
  constant y : integer := p.x + 1;
end package;

package derived is new work.wrapper generic map (work.actual);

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

/-- Reject omitted subprograms without defaults. -/
private def missingCase : Case :=
  {label := "missing", expected := .reject "missing actual", source := "package ops is
  generic (type t; k : t; function f(x, y : t) return t);
  function apply(x : t) return t;
end package;

package body ops is
  function apply(x : t) return t is
  begin
    return f(x, k);
  end function;
end package body;

entity bench is
end entity;

architecture sim of bench is
  package a is new work.ops generic map (integer, 1);
begin
  process
  begin
    null;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Reject a second association for the same generic. -/
private def repeatCase : Case :=
  {label := "repeat", expected := .reject "duplicate generic association", source := "package scale is
  generic (n : integer := 2);
  function apply(x : integer) return integer;
end package;

package body scale is
  function apply(x : integer) return integer is
  begin
    return n * x;
  end function;
end package body;

entity bench is
end entity;

architecture sim of bench is
  package a is new work.scale generic map (n => 1, n => 2);
begin
  process
  begin
    null;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Give a local generic package body access to the instance constant. -/
private def nestedCase : Case :=
  {label := "nested", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  package local is
    generic (n : integer);
    function offset(x : integer) return integer;
  end package;

  package body local is
    function offset(x : integer) return integer is
    begin
      return n + x;
    end function;
  end package body;

  package plus_two is new local generic map (2);
begin
  process
  begin
    assert plus_two.offset(7) = 9 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Specialize a generic function whose specification and body are separate. -/
private def completionCase : Case :=
  {label := "completion", expected := .complete, source := "package functions is
  function identity generic (type t) parameter (x : t) return t;
end package;

package body functions is
  function identity generic (type t) parameter (x : t) return t is
  begin
    return x;
  end function;
end package body;

entity bench is
end entity;

architecture sim of bench is
  function echo is new work.functions.identity generic map (integer);
begin
  process
  begin
    assert echo(42) = 42 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Associate individual record fields in reverse order and copy back once. -/
private def fieldsCase : Case :=
  {label := "fields", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  type pair is record
    x, y : integer;
  end record;
  procedure adjust(variable p : inout pair) is
  begin
    p.x := p.x + 1;
    p.y := p.y - 1;
  end procedure;
begin
  process
    variable a : integer := 3;
    variable b : integer := 7;
  begin
    adjust(p.y => a, p.x => b);
    assert a = 2 and b = 8 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Require lexical conformance of the full constant declaration. -/
private def baddeferredCase : Case :=
  {label := "baddeferred", expected := .reject "lexically conform", source := "package items is
  constant n : integer;
end package;

package body items is
  constant n : natural := 1;
end package body;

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

/-- Preserve output appended by WRITE after a function call. -/
private def textCase : Case :=
  {label := "text", expected := .complete, source := "use std.textio.all;

entity bench is
end entity;

architecture sim of bench is
  function ident(x : integer) return integer is
  begin
    return x;
  end function;
begin
  process
    variable row : line;
  begin
    write(row, ident(3));
    write(row, ident(4));
    assert row.all = \"34\" severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Looking up the completion must not make it visible to earlier initializers. -/
private def prematureCase : Case :=
  {label := "premature", expected := .reject "premature use", source := "package items is
  constant a, b : integer;
end package;

package body items is
  constant a : integer := b;
  constant b : integer := 1;
end package body;

entity bench is
end entity;

architecture sim of bench is
begin
end architecture;"}

/-- The second selection requires the first parentheses to supply arguments. -/
private def chainedCase : Case :=
  {label := "chained", expected := .complete, source := "entity bench is
end entity;

architecture sim of bench is
  type pair is array (1 to 2) of integer;
  function make(n : integer := 9) return pair is
  begin
    return (n, n + 1);
  end function;
begin
  process
    variable k : integer;
  begin
    k := make(2)(1);
    assert k = 2 severity failure;
    k := make(2);
    assert k = 10 severity failure;
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Use identical source text for native and reference runs. -/
def cases : List Case := [
  pkgCase, typesCase, subCase, recCase, indexCase, prematureCase, chainedCase,
  pkgformalCase, packageConstraint "constrained" "41", packageConstraint "defaultmap" "default",
  packageConstraint "badmap" "42" (.reject "does not match the interface package generic map"),
  impureCase, procedureCase, genericentityCase, conversionsCase,
  deferredCase, defaultsCase, boxCase, subprocCase, wrongprofileCase,
  mismatchpkgCase, missingCase, repeatCase, nestedCase, completionCase,
  fieldsCase, baddeferredCase, textCase]

/-- Deep recursion must fail with a source diagnostic before exhausting the host stack. -/
private def checkDepth (source : String) : IO Unit := do
  let file ← IO.ofExcept (ResolvedCore.SourceFile.ofText "depth.vhdl" source)
  let program ← IO.ofExcept ((ResolvedCore.Semantic.Concurrent.analyzeFiles [file]).mapError reprStr)
  let design ← IO.ofExcept ((ResolvedCore.Semantic.Concurrent.elaborateProgram program
    {entity := "bench"}).mapError reprStr)
  let .error errors := Simulation.run design
    | throw (IO.userError "unbounded recursion escaped the call depth limit")
  unless errors.any (fun e => e.code == .executionLimit && e.origin.span.isSome &&
      e.message.contains "call depth") do
    throw (IO.userError s!"incorrect recursion diagnostic {repr errors}")

/-- Exercise the ordinary benches and the interpreter's own resource limits. -/
def run : IO Unit := do
  let cases := cases ++ GenericTypes.cases
  cases.forM check
  checkDepth (recCase.source.replace "fact(6)" "fact(72)")
  checkDepth (procedureCase.source.replace "add_to(x, 4)" "add_to(x, 302)")
  IO.println s!"Passed {cases.length} generic and subprogram cases."

end LeanVHDLTest.GenericTests
