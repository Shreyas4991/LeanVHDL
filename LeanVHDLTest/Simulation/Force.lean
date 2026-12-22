/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Scheduling.ForcedSignal
import LeanVHDLTest.Simulation.Composite

/-!
# Force and release tests

The benches distinguish effective values from driving values and check
when each change becomes visible. They also cover composite selections,
signal parameters and the restrictions on targets in VHDL-2008 §10.5.
Both test drivers run the same sources.
-/

namespace LeanVHDLTest.ForceTests

open LeanVHDL Composite

/-- The example checks the delta immediately after the release. -/
private def pulse : Case :=
  {label := "force-pulse", source := Examples.Scheduling.ForcedSignal.source.source, expected := .complete}

/-- A whole-vector resolver whose empty input differs from the declared default. -/
private def pairDeclarations : String :=
  "subtype pair is bit_vector(1 downto 0);
    type sources is array(natural range <>) of pair;
    function pick(v : sources) return pair is
    begin
      if v'length = 0 then return \"10\"; end if;
      return v(v'left);
    end function;
    signal q : pick pair := \"00\";"

/-- An undriven signal can be forced. Each request alone creates a delta cycle. -/
private def checkDelta : Case :=
  design "force-delta"
    "signal q : bit := '0';"
    ""
    "q <= force '1';
    assert q = '0';
    wait for 0 ns;
    assert q = '1' and q'event;
    q <= release;
    wait for 0 ns;
    assert q = '0' and q'event;"

/-- A same-value force is activity and wakes a transaction observer without an event. -/
private def checkSame : Case :=
  design "force-same"
    "signal q : bit := '0';"
    ""
    "q <= force '0';
    wait for 0 ns;
    assert q'active and not q'event and q'transaction'event;
    q <= release;
    wait for 0 ns;
    assert q'active and not q'event and q'transaction'event;"

/-- The process driver continues to accept transactions under a force. -/
private def checkDriver : Case :=
  design "force-driver"
    "signal q : bit := '0';"
    ""
    "q <= '1' after 1 ns;
    q <= force '0';
    wait for 500 ps;
    assert q'driving_value = '0' report \"premature driver update\";
    wait for 500 ps;
    assert q = '0' and q'active and not q'event;
    assert q'driving and q'driving_value = '1';
    q <= release;
    wait for 0 ns;
    assert q = '1';"

/-- The two modes can coexist. Releasing one leaves the other intact. -/
private def checkBoth : Case :=
  design "force-both"
    "signal q : bit := '0';"
    ""
    "q <= force out '1';
    q <= force in '0';
    wait for 1 ns;
    assert q = '0';
    q <= release;
    wait for 1 ns;
    assert q = '1';
    q <= release out;
    wait for 1 ns;
    assert q = '0';"

/-- A force takes precedence over a release scheduled for the same update. -/
private def checkPriority : Case :=
  design "force-priority"
    "signal q : bit := '0';"
    ""
    "q <= force '1';
    q <= release;
    wait for 0 ns;
    assert q = '1';"

/-- A missing final alternative leaves a prior force undisturbed. -/
private def checkConditional : Case :=
  design "force-conditional"
    "signal q : bit := '0';"
    ""
    "q <= force '1' when true else '0';
    wait for 1 ns;
    assert q = '1';
    q <= force '0' when false;
    wait for 1 ns;
    assert q = '1';
    q <= force '1' when false else '0';
    wait for 1 ns;
    assert q = '0';"

/-- The selector chooses one expression and shares the explicit mode across branches. -/
private def checkSelected : Case :=
  design "force-selected"
    "signal q : bit;
    signal sel : integer := 1;"
    ""
    "with sel select q <= force out '0' when 0, '1' when others;
    wait for 1 ns;
    assert q = '1';
    q <= release out;
    wait for 1 ns;
    assert q = '0';"

/-- Process sensitivity includes the forced expression but excludes the destination. -/
private def checkAll : Case :=
  design "force-all"
    "signal d, q : bit;"
    "d <= '1' after 1 ns, '0' after 2 ns;
    process(all)
    begin
      q <= force d;
    end process;"
    "wait for 1 ns;
    wait for 0 ns;
    assert q = '1';
    wait for 1 ns;
    wait for 0 ns;
    assert q = '0';"

/-- Whole-vector forces can be released one position at a time on independently resolved elements. -/
private def checkSlice : Case :=
  design "force-slice"
    "signal q : std_logic_vector(3 downto 0) := \"0000\";"
    ""
    "q <= force \"1111\";
    wait for 1 ns;
    q(2 downto 1) <= release;
    wait for 1 ns;
    assert q = \"1001\";
    q <= release;
    wait for 1 ns;
    assert q = \"0000\";"
    (header := "library ieee; use ieee.std_logic_1164.all;")

/-- Each dynamic index is sampled when the corresponding statement executes. -/
private def checkDynamic : Case :=
  design "force-dynamic"
    "signal q : bit_vector(1 downto 0);
    signal i : natural := 0;"
    ""
    "q(i) <= force '1';
    i <= 1;
    wait for 1 ns;
    assert q = \"01\";
    q(i) <= force '1';
    q(0) <= release;
    wait for 1 ns;
    assert q = \"10\";"

/-- Forcing a record field leaves the adjacent scalar unchanged. -/
private def checkRecord : Case :=
  design "force-record"
    "type flags is record a, b : bit; end record;
    signal q : flags;"
    ""
    "q.b <= force '1';
    wait for 1 ns;
    assert q.a = '0' and q.b = '1';
    q.b <= release;
    wait for 1 ns;
    assert q.b = '0';"

/-- An INOUT formal defaults to the driving side and retains its actual across a wait. -/
private def checkProcedure : Case :=
  design "force-procedure"
    "signal q : bit;
    procedure hold(signal x : inout bit) is
    begin
      x <= force '1';
      wait for 1 ns;
      assert x = '1';
      x <= release;
    end procedure;"
    ""
    "hold(q);
    wait for 0 ns;
    assert q = '0';"

/-- The register holds its underlying driving value across an effective force and disconnection. -/
private def checkRegister : Case :=
  design "force-register"
    "signal q : std_logic register := '0';"
    ""
    "q <= '1';
    wait for 1 ns;
    q <= force '0';
    wait for 1 ns;
    q <= null;
    wait for 1 ns;
    assert q = '0';
    q <= release;
    wait for 1 ns;
    assert q = '1';"
    (header := "library ieee; use ieee.std_logic_1164.all;")

/-- Forcing a resolved signal adds no extra source. Release resolves its current drivers. -/
private def checkResolved : Case :=
  design "force-resolved"
    "signal q : std_logic;"
    "q <= '1';
    q <= '0';"
    "wait for 1 ns;
    assert q = 'X';
    q <= force '1';
    wait for 1 ns;
    assert q = '1';
    q <= release;
    wait for 1 ns;
    assert q = 'X';"
    (header := "library ieee; use ieee.std_logic_1164.all;")

/-- A forced input hides changes to its actual until release. -/
private def checkInput : Case :=
  design "force-input"
    "signal q : bit := '0';"
    "u : entity work.child port map (q);
    q <= '1' after 2 ns;"
    "wait for 1 ns;
    assert q = '0' report \"input force escaped to parent\";
    wait for 3 ns;"
    (header := "entity child is
  port (x : in bit);
end entity;

architecture rtl of child is
begin
  process
  begin
    x <= force '1';
    wait for 1 ns;
    assert x = '1';
    x <= force '0';
    wait for 1 ns;
    assert x = '0';
    x <= release;
    wait for 1 ns;
    assert x = '1';
    wait;
  end process;
end architecture;")

/-- A default force on an output drives its parent. An IN force affects only local reads. -/
private def checkOutput : Case :=
  design "force-output"
    "signal q : bit := '0';"
    "u : entity work.child port map (q);"
    "wait for 1 ns;
    assert q = '1';
    wait for 2 ns;
    assert q = '0';"
    (header := "entity child is
  port (x : out bit);
end entity;

architecture rtl of child is
begin
  process
  begin
    x <= force '1';
    x <= force in '0';
    wait for 1 ns;
    assert x = '0';
    x <= release;
    wait for 1 ns;
    assert x = '0';
    wait;
  end process;
end architecture;")

/-- A bidirectional port has a driving override and an independently forced local read. -/
private def checkInout : Case :=
  design "force-inout"
    "signal q : bit := '0';"
    "u : entity work.child port map (q);"
    "wait for 1 ns;
    assert q = '1';
    wait for 2 ns;
    assert q = '0';"
    (header := "entity child is
  port (x : inout bit);
end entity;

architecture rtl of child is
begin
  process
  begin
    x <= force '1';
    x <= force in '0';
    wait for 1 ns;
    assert x = '0';
    x <= release;
    wait for 1 ns;
    assert x = '0';
    wait;
  end process;
end architecture;")

/-- An input port cannot supply a driving value. -/
private def checkInputOut : Case :=
  design "force-input-out"
    "signal q : bit := '0';"
    "u : entity work.child port map (q);"
    "wait for 1 ns;"
    (header := "entity child is
  port (x : in bit);
end entity;

architecture rtl of child is
begin
  process
  begin
    x <= force out '1';
    wait;
  end process;
end architecture;")
    (expected := .reject "cannot force or release out")

/-- An aggregate cannot be the target of a force. -/
private def checkAggregate : Case :=
  design "force-aggregate"
    "signal a, b : bit;"
    ""
    "(a, b) <= force \"10\";"
    (expected := .reject "force and release require a signal name")

/-- A variable cannot be forced. -/
private def checkVariable : Case :=
  design "force-variable"
    "signal q : bit := '0';"
    "process
      variable x : bit;
    begin
      x <= force '1';
      wait;
    end process;"
    "wait for 1 ns;"
    (expected := .reject "force and release require a signal name")

/-- A single scalar cannot be forced under a whole-vector resolver. -/
private def checkMember : Case :=
  design "force-member"
    pairDeclarations
    ""
    "q(0) <= force '1';"
    (expected := .reject "member of a resolved composite")

/-- A complete signal with a composite resolver accepts an override. -/
private def checkWhole : Case :=
  design "force-whole"
    pairDeclarations
    "q <= \"00\";"
    "q <= force \"11\";
    wait for 1 ns;
    assert q = \"11\";
    q <= release;
    wait for 1 ns;
    assert q = \"00\";"

/-- The forced value must fit the scalar subtype at execution. -/
private def checkBounds : Case :=
  design "force-bounds"
    "signal q : integer range 0 to 2;
    signal n : integer := 3;"
    ""
    "q <= force n;"
    (expected := .bounds "value violates its declared subtype")

/-- A signal parameter retains the bounds and direction of each actual. -/
private def checkFormal : Case :=
  design "force-formal"
    "signal q : bit_vector(3 downto 0) := \"1111\";
    signal r : bit_vector(4 to 5) := \"11\";
    procedure hold(signal x : in bit_vector) is
    begin
      x <= force (x'range => '0');
      wait for 0 ns;
      assert x = (x'range => '0');
      x <= release;
    end procedure;"
    ""
    "hold(q);
    wait for 0 ns;
    assert q = \"1111\";
    hold(r);
    wait for 0 ns;
    assert r = \"11\";"

/-- An omitted mode on a child output propagates to the parent. -/
private def checkDefaultOutput : Case :=
  design "force-default-output"
    "signal q : bit := '0';"
    "u : entity work.child port map (q);"
    "wait for 1 ns;
    assert q = '1';
    wait for 2 ns;
    assert q = '0';"
    (header := "entity child is
  port (x : out bit);
end entity;

architecture rtl of child is
begin
  process
  begin
    x <= force '1';
    wait for 2 ns;
    x <= release;
    wait;
  end process;
end architecture;")

/-- An alias denotes the same scalar slots as the original signal. -/
private def checkAlias : Case :=
  design "force-alias"
    "signal q : bit_vector(1 downto 0);
    alias v : bit_vector(2 to 3) is q;"
    ""
    "v(2) <= force '1';
    wait for 1 ns;
    assert q = \"10\";
    q(1) <= release;
    wait for 0 ns;
    assert v = \"00\";"

/-- A different process can release an override on an undriven scalar. -/
private def checkAcross : Case :=
  design "force-across"
    "signal q : bit := '0';"
    "process
    begin
      q <= force '1';
      wait;
    end process;"
    "wait for 1 ns;
    assert q = '1';
    q <= release;
    wait for 0 ns;
    assert q = '0';"

/-- The explicit mode on a release affects only that side. -/
private def checkReleaseOut : Case :=
  design "force-release-out"
    "signal q : bit := '0';"
    ""
    "q <= force '1';
    wait for 0 ns;
    q <= release out;
    wait for 0 ns;
    assert q = '1';
    q <= release;
    wait for 0 ns;
    assert q = '0';"

/-- A member of a whole-composite resolved signal cannot be released. -/
private def checkReleaseMember : Case :=
  design "force-release-member"
    pairDeclarations
    ""
    "q(0) <= release;"
    (expected := .reject "member of a resolved composite")

/-- A signal without a driver uses its default value after release. -/
private def checkEmpty : Case :=
  design "force-empty"
    pairDeclarations
    ""
    "assert q = \"00\" report \"initial value replaced by empty resolution\";
    q <= force \"11\";
    wait for 1 ns;
    assert q = \"11\";
    q <= release;
    wait for 1 ns;
    assert q = \"00\" report \"released value replaced by empty resolution\";"

/-- A direct input follows the guard again on release. -/
private def checkGuardPort : Case :=
  design "force-guard-port"
    "signal en : boolean := true;"
    "en <= false after 1 ns;
    gate : block (en)
    begin
      u : entity work.child port map (guard);
    end block;"
    "wait for 3 ns;"
    (header := "entity child is
  port (x : in boolean);
end entity;

architecture rtl of child is
begin
  process
  begin
    x <= force true;
    wait for 1 ns;
    assert x report \"guard update overrode forced input\";
    x <= release;
    wait for 0 ns;
    assert not x;
    wait;
  end process;
end architecture;")

/-- All fixtures for the native and optional GHDL runners. -/
def cases : List Case := [
  pulse, checkDelta, checkSame, checkDriver, checkBoth,
  checkPriority, checkConditional, checkSelected, checkAll, checkSlice,
  checkDynamic, checkRecord, checkProcedure, checkRegister, checkResolved,
  checkInput, checkOutput, checkInout, checkInputOut, checkAggregate,
  checkVariable, checkMember, checkWhole, checkBounds, checkFormal,
  checkDefaultOutput, checkAlias, checkAcross, checkReleaseOut, checkReleaseMember,
  checkEmpty, checkGuardPort]

/-- Check each successful completion and every expected diagnostic. -/
def run : IO Unit := do
  cases.forM check
  IO.println s!"Passed {cases.length} force and release cases."

end LeanVHDLTest.ForceTests
