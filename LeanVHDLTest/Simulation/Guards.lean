/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Scheduling.GuardedBus
import LeanVHDLTest.Simulation.Composite

/-!
# Block guard and disconnection tests

The benches check same-cycle guard activity, dependent attributes, direct
ports and nested scopes. Timed disconnections exercise independent drivers,
resolution with empty input and cancellation of pending null transactions.
The differential runner uses these same sources in VHDL-2008 mode.
-/

namespace LeanVHDLTest.GuardTests

open LeanVHDL Composite

/-- Declarations for the IEEE resolved signals used by these benches. -/
private def logic := "library ieee; use ieee.std_logic_1164.all;"

/-- Require the intended diagnostic at analysis time. -/
private def invalid (label declarations concurrent statements reason : String)
    (code : ResolvedCore.ErrorCode) (header := "") : Case :=
  {design label declarations concurrent statements header (.reject reason) with expectedCode := some code}

/-- An unchanged transaction activates the guard without producing an event. -/
private def activity : Case :=
  design "guard-cycle"
    "signal en : boolean := true;
    signal q : bit;"
    "en <= true after 1 ns, false after 2 ns, true after 3 ns;
    gate : block (en)
    begin
      q <= guarded '1';
      process
      begin
        assert guard and not guard'active severity failure;
        wait for 1 ns;
        assert guard and guard'active and not guard'event severity failure;
        wait for 1 ns;
        assert not guard and guard'event severity failure;
        wait for 1 ns;
        assert guard and guard'event severity failure;
        wait;
      end process;
    end block;"
    "wait for 0 ns;
    assert q = '1';
    wait for 4 ns;"

/-- A timer expiry can update the guard and an attribute of that guard in one cycle. -/
private def timers : Case :=
  design "guard-timer"
    "signal d : bit;"
    "d <= '1' after 1 ns;
    gate : block (d'stable(2 ns))
    begin
      process
      begin
        assert guard and guard'stable(1 ns);
        wait for 1 ns;
        assert not guard and not guard'stable(1 ns);
        wait for 1 ns;
        assert not guard and guard'stable(1 ns);
        wait for 1 ns;
        assert guard and guard'event and not guard'stable(1 ns);
        wait;
      end process;
    end block;"
    "wait for 4 ns;"

/-- An input port receives its parent guard before processes resume. The nested guard shadows it. -/
private def nestedInputs : Case :=
  design "guard-input"
    "signal en : boolean := false;"
    "en <= true after 1 ns;
    gate : block (en)
    begin
      child : entity work.monitor port map (guard);
      nested : block (not guard)
      begin
        process
        begin
          assert guard;
          wait for 1 ns;
          assert not guard and guard'event;
          wait;
        end process;
      end block;
    end block;"
    "wait for 2 ns;"
    (header := "entity monitor is
  port (x : in boolean);
end entity;

architecture sim of monitor is
begin
  process
  begin
    assert not x;
    wait for 1 ns;
    assert x and x'event;
    wait;
  end process;
end architecture;")

/-- A bus resolves an empty source list while a register holds its previous value. -/
private def kinds : Case :=
  {label := "guard-kind", source := Examples.Scheduling.GuardedBus.source.source, expected := .complete}

/-- Disconnect each opposing driver separately before resolving the empty bus. -/
private def opposingDrivers : Case :=
  design "guard-multiple"
    "signal a, b : boolean := true;
    signal wire : std_logic bus := 'Z';
    disconnect all : std_logic after 1 ns;"
    "a <= false after 1 ns;
    b <= false after 3 ns;
    hi : block (a)
    begin
      wire <= guarded '1';
    end block;
    lo : block (b)
    begin
      wire <= guarded '0';
    end block;"
    "wait for 1 ns;
    assert wire = 'X';
    wait for 1 ns;
    assert wire = '0';
    wait for 2 ns;
    assert wire = 'Z';"
    (header := logic)

/-- Reasserting the guard cancels a pending disconnection. -/
private def cancellation : Case :=
  design "guard-cancel"
    "signal guard : boolean := true;
    signal wire : std_logic bus := '0';
    disconnect wire : std_logic after 3 ns;"
    "guard <= false after 1 ns, true after 2 ns, false after 5 ns;
    wire <= guarded '1' when true else '0';"
    "wait for 4 ns;
    assert wire = '1' and not wire'active;
    wait for 4 ns;
    assert wire = 'Z';"
    (header := logic)

/-- A single transport waveform can disconnect and reconnect the same driver. -/
private def nullWaveform : Case :=
  design "guard-null"
    "signal wire : std_logic bus := '0';"
    ""
    "wire <= transport '1' after 1 ns, null after 2 ns, '0' after 4 ns;
    wait for 1 ns;
    assert wire'driving and wire'driving_value = '1';
    wait for 1 ns;
    assert not wire'driving and wire = 'Z';
    wait for 2 ns;
    assert wire'driving and wire'driving_value = '0';"
    (header := logic)

/-- Distinct scalar disconnection times apply to one vector assignment. -/
private def elementDelays : Case :=
  design "guard-elements"
    "signal guard : boolean := true;
    signal pair : std_logic_vector(1 downto 0) bus;
    disconnect pair(0) : std_ulogic after 1 ns;
    disconnect pair(1) : std_ulogic after 2 ns;"
    "guard <= false after 1 ns;
    pair <= guarded \"10\";"
    "wait for 2 ns;
    assert pair = \"1Z\";
    wait for 1 ns;
    assert pair = \"ZZ\";"
    (header := logic)

/-- DRIVING reflects the current transaction of the calling process. -/
private def driving : Case :=
  design "guard-driving"
    "signal wire : std_logic bus := '0';"
    ""
    "wire <= '1';
    wait for 0 ns;
    assert wire'driving and wire'driving_value = '1';
    wire <= null after 1 ns;
    wait for 1 ns;
    assert not wire'driving and wire = 'Z';
    wire <= '0';
    wait for 0 ns;
    assert wire'driving and wire'driving_value = '0';"
    (header := logic)

/-- A selected assignment disconnects the entire constrained vector. -/
private def selectedVector : Case :=
  design "guard-vector"
    "signal guard : boolean := true;
    signal pair : std_logic_vector(1 downto 0) bus;
    disconnect pair : std_logic_vector after 1 ns;"
    "guard <= false after 1 ns;
    with guard select pair <= guarded \"10\" when true, \"00\" when false;"
    "wait for 1 ns;
    assert pair = \"10\";
    wait for 1 ns;
    assert pair = \"ZZ\";"
    (header := logic)

/-- A resolver whose empty input is distinguishable from either driven value. -/
private def compositeSignals :=
    "subtype pair is bit_vector(1 downto 0);
    type drivers is array (natural range <>) of pair;
    function merge(v : drivers) return pair is
    begin
      if v'length = 0 then return \"11\"; end if;
      return v(v'left);
    end function;
    signal wire : merge pair bus := \"00\";
    signal held : merge pair register := \"00\";"

/-- An empty composite resolver input is observable only on the bus. -/
private def emptyResolver : Case :=
  design "guard-resolver"
    compositeSignals
    ""
    "wire <= \"10\";
    held <= \"01\";
    wait for 0 ns;
    assert wire = \"10\" and held = \"01\";
    wire <= null;
    held <= null;
    wait for 0 ns;
    assert wire = \"11\" and held = \"01\";"

/-- An instance generic supplies the static disconnection time. -/
private def genericDelay : Case :=
  design "guard-generic"
    "signal en : boolean := true;"
    "en <= false after 1 ns;
    gate : block (en)
      generic (lag : time);
      generic map (2 ns);
      signal wire : std_logic bus := '0';
      disconnect wire : std_logic after lag;
    begin
      wire <= guarded '1';
      process
      begin
        wait for 2 ns;
        assert wire = '1';
        wait for 1 ns;
        assert wire = 'Z' and wire'event;
        wait;
      end process;
    end block;"
    "wait for 4 ns;"
    (header := logic)

/-- Even an unaffected true branch needs a driver for the false branch. -/
private def unaffected : Case :=
  design "guard-empty"
    "signal guard : boolean := true;
    signal wire : std_logic bus := '1';"
    "guard <= false after 1 ns;
    wire <= guarded unaffected;"
    "wait for 1 ns;
    assert wire = '1';
    wait for 0 ns;
    assert wire = 'Z';"
    (header := logic)

/-- The default zero delay produces a transaction in the next delta. -/
private def defaultDelay : Case :=
  design "guard-default"
    "signal guard : boolean := true;
    signal wire : std_logic bus := '0';"
    "guard <= false after 1 ns;
    wire <= guarded '1';"
    "wait for 1 ns;
    assert wire = '1';
    wait for 0 ns;
    assert wire = 'Z' and wire'event;"
    (header := logic)

/-- An ordinary signal cannot be the target of a disconnection specification. -/
private def ordinaryTarget : Case :=
  invalid "guard-ordinary"
    "signal q : bit;
    disconnect q : bit after 1 ns;"
    ""
    "wait for 1 ns;"
    "requires a guarded signal" .invalidBinding

/-- The implicit guard cannot acquire a process driver. -/
private def guardSource : Case :=
  invalid "guard-source"
    "signal en : boolean;"
    "gate : block (en)
    begin
      guard <= true;
    end block;"
    "wait for 1 ns;"
    "implicit GUARD signal cannot have a source" .typeMismatch

/-- A signal value cannot determine a static disconnection time. -/
private def dynamicDelay : Case :=
  invalid "guard-nonstatic"
    "signal d : time := 1 ns;
    signal wire : std_logic bus;
    disconnect wire : std_logic after d;"
    ""
    "wait for 1 ns;"
    "disconnection time must be static" .typeMismatch
    (header := logic)

/-- The specification must repeat the declared subtype mark. -/
private def wrongMark : Case :=
  invalid "guard-mark"
    "subtype level is std_logic;
    signal wire : level bus;
    disconnect wire : std_logic after 1 ns;"
    ""
    "wait for 1 ns;"
    "disconnection type mark differs" .typeMismatch
    (header := logic)

/-- Two specifications for the same scalar conflict even at different times. -/
private def duplicateDelay : Case :=
  {design "guard-duplicate"
    "signal s : std_logic bus;
    disconnect s : std_logic after 1 ns;
    disconnect s : std_logic after 2 ns;"
    ""
    "wait for 1 ns;"
    (header := logic)
    (expected := .drivers "multiple disconnection specifications" "disconnection already specified for signal") with
      expectedCode := some .invalidBinding}

/-- A nested block cannot specify disconnection for an enclosing signal. -/
private def enclosingSignal : Case :=
  invalid "guard-scope"
    "signal s : std_logic bus;"
    "gate : block
      disconnect s : std_logic after 1 ns;
    begin
    end block;"
    "wait for 1 ns;"
    "requires a guarded signal" .invalidBinding
    (header := logic)

/-- A wildcard closes the list of guarded declarations with that type mark. -/
private def lateDeclaration : Case :=
  invalid "guard-late"
    "disconnect all : std_logic after 1 ns;
    signal s : std_logic bus;"
    ""
    "wait for 1 ns;"
    "guarded signal declared after wildcard" .invalidBinding
    (header := logic)

/-- A statically negative time is invalid even on an undriven signal. -/
private def negativeDelay : Case :=
  invalid "guard-negative"
    "signal s : std_logic bus;
    disconnect s : std_logic after -1 ns;"
    ""
    "wait for 1 ns;"
    "negative disconnection time" .invalidLiteral
    (header := logic)

/-- An output association cannot supply the value of an implicit guard. -/
private def outputSource : Case :=
  invalid "guard-output"
    "signal en : boolean;"
    "gate : block (en)
    begin
      p : entity work.driver port map (guard);
    end block;"
    "wait for 1 ns;"
    "implicit GUARD signal cannot have a source" .typeMismatch
    (header := "entity driver is
  port (x : out boolean);
end entity;

architecture rtl of driver is
begin
  x <= true;
end architecture;")

/-- DRIVING_VALUE has no value while the calling driver is disconnected. -/
private def disconnectedRead : Case :=
  design "guard-bad-read"
    "signal wire : std_logic bus;"
    ""
    "wire <= null;
    wait for 0 ns;
    assert wire'driving_value = 'U';"
    (header := logic)
    (expected := .runtimeDriver "DRIVING_VALUE read while driver is disconnected" "no active driver in process for signal")

/-- A source of a whole-composite resolver must disconnect as a unit. -/
private def partialSource : Case :=
  design "guard-partial"
    compositeSignals
    ""
    "wire <= \"10\";
    wait for 0 ns;
    wire(1) <= null;
    wait for 0 ns;"
    (expected := .runtimeDriver "partially disconnected source" "null-transaction required")

/-- A slice retains the vector type mark. The remaining bit uses the default delay. -/
private def sliceDelay : Case :=
  design "guard-null-slice"
    "signal pair : std_logic_vector(1 downto 0) bus;
    signal guard : boolean := true;
    disconnect pair(0 downto 0) : std_logic_vector after 1 ns;"
    "guard <= false after 1 ns;
    pair <= guarded \"11\";"
    "wait for 1 ns;
    wait for 0 ns;
    assert pair = \"Z1\";
    wait for 1 ns;
    assert pair = \"ZZ\";"
    (header := logic)

/-- A guard condition cannot refer to a later block header declaration. -/
private def forwardReference : Case :=
  invalid "guard-header"
    "signal en : boolean := true;"
    "b : block (enable)
      port (enable : in boolean);
      port map (en);
    begin
    end block;"
    "wait for 1 ns;"
    "unknown source declaration" .unresolvedName

/-- Independent benches shared by the simulator and differential suites. -/
def cases : List Case := [
  activity, timers, nestedInputs, kinds, opposingDrivers, cancellation,
  nullWaveform, elementDelays, driving, selectedVector, emptyResolver, genericDelay,
  unaffected, defaultDelay, ordinaryTarget, guardSource, dynamicDelay, wrongMark,
  duplicateDelay, enclosingSignal, lateDeclaration, negativeDelay, outputSource,
  disconnectedRead, partialSource, sliceDelay, forwardReference]

/-- Waveform sampling must see the initialized guard, both changes and
no transition at the unchanged transaction. -/
private def guardTrace : IO Unit := do
  let source ← IO.ofExcept (ResolvedCore.SourceFile.ofText "fixture.vhdl" activity.source)
  let trace ← IO.ofExcept (LeanVHDL.trace source.tree)
  let some history := trace.history "bench.gate.guard"
    | throw (IO.userError "missing block GUARD waveform")
  let samples := history.map fun (atTime, value) =>
    (atTime.timeFs, atTime.delta, value == ResolvedCore.Semantic.boolValue true)
  unless samples == [(0, 0, true), (2000000, 0, false), (3000000, 0, true)] do
    throw (IO.userError s!"unexpected GUARD waveform {repr samples}")

/-- Every positive case must reach the final report with no assertion errors. -/
def run : IO Unit := do
  cases.forM check
  guardTrace
  IO.println s!"Passed {cases.length} block guard and disconnection cases."

end LeanVHDLTest.GuardTests
