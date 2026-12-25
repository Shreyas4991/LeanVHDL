/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Simulation.Composite

/-!
# Event history of composite delayed signals

Each bench selects part of a delayed value and checks its own bounds, events
or activity. Explicit transport assignments provide independent controls for
the implicit process in IEEE 1076-2008 §16.2.4.
-/

namespace LeanVHDLTest.Delayed

open Composite

/-- Explicit sensitivity, inferred sensitivity and a wait all observe the same bit. -/
private def delayedBit : Case :=
  design "delayedBit"
    "signal x : bit_vector(5 downto 4) := \"00\";
  signal calls, inferred : natural := 0;"
    "x <= \"10\" after 1 ns, \"11\" after 2 ns, \"01\" after 3 ns;
  process(x'delayed(1 ns)(4))
    variable n : natural := 0;
  begin
    n := n + 1;
    calls <= n;
  end process;

  process(all)
    variable n : natural := 0;
  begin
    if x'delayed(1 ns)(4) = '1' then
      n := n + 1;
    end if;
    inferred <= n;
  end process;"
    "wait on x'delayed(1 ns)(4) for 5 ns;
    assert now = 3 ns report \"wrong wake time for bit 4\" severity failure;
    assert x'delayed(1 ns)(4)'last_value = '0' severity failure;
    assert rising_edge(x'delayed(1 ns)(4)) severity failure;
    wait for 2 ns;
    assert calls = 2 and inferred = 1 report \"neighbor woke a process\" severity failure;"

/-- A whole-vector transaction activates even the bit whose value stays constant. -/
private def delayedActivity : Case :=
  design "delayedActivity"
    "signal x : bit_vector(5 downto 4) := \"00\";"
    "x <= \"10\" after 1 ns, \"11\" after 2 ns, \"01\" after 3 ns;"
    "wait for 2 ns;
    assert x'delayed(1 ns)(4)'active and not x'delayed(1 ns)(4)'event
      report \"unchanged delayed bit lost activity\" severity failure;
    assert not x(4)'delayed(1 ns)'active severity failure;
    assert x'delayed(1 ns)(5)'event severity failure;
    wait for 2 ns;
    assert x'delayed(1 ns)'last_value = \"11\" severity failure;
    assert x'delayed(1 ns)(4)'last_active = 0 ns severity failure;
    assert x'delayed(1 ns)(4)'last_event = 1 ns severity failure;"

/-- Apply the same checks to the equivalent explicit transport assignment. -/
private def delayedActivityControl : Case :=
  design "delayedActivityControl"
    "signal x : bit_vector(5 downto 4) := \"00\";
  signal copy : bit_vector(5 downto 4);"
    "x <= \"10\" after 1 ns, \"11\" after 2 ns, \"01\" after 3 ns;
  copy <= transport x after 1 ns;"
    "wait for 2 ns;
    assert copy(4)'active and not copy(4)'event severity failure;
    assert not x(4)'delayed(1 ns)'active severity failure;
    assert copy(5)'event severity failure;
    wait for 2 ns;
    assert copy'last_value = \"11\" severity failure;
    assert copy(4)'last_active = 0 ns severity failure;
    assert copy(4)'last_event = 1 ns severity failure;"

/-- An ascending slice has its own previous value and retains its lower bound. -/
private def delayedSlice : Case :=
  design "delayedSlice"
    "signal x : bit_vector(3 to 6) := \"0000\";"
    "x <= \"1000\" after 1 ns, \"1100\" after 2 ns, \"1110\" after 3 ns;"
    "wait on x'delayed(1 ns)(4 to 5) for 5 ns;
    assert now = 3 ns and x'delayed(1 ns)(4 to 5) = \"10\" severity failure;
    wait for 1 ns;
    assert x'delayed(1 ns)(4 to 5)'last_value = \"10\" severity failure;
    assert x'delayed(1 ns)(4 to 5)'left = 4 severity failure;"

/-- Use an explicit transport driver for the same slice and bounds. -/
private def delayedSliceControl : Case :=
  design "delayedSliceControl"
    "signal x : bit_vector(3 to 6) := \"0000\";
  signal copy : bit_vector(3 to 6);"
    "x <= \"1000\" after 1 ns, \"1100\" after 2 ns, \"1110\" after 3 ns;
  copy <= transport x after 1 ns;"
    "wait on copy(4 to 5) for 5 ns;
    assert now = 3 ns and copy(4 to 5) = \"10\" severity failure;
    wait for 1 ns;
    assert copy(4 to 5)'last_value = \"10\" severity failure;
    assert copy(4 to 5)'left = 4 severity failure;"

/-- An event outside a one-element slice must leave the process suspended. -/
private def delayedSliceWait : Case :=
  design "delayedSliceWait"
    "signal x : bit_vector(5 downto 4) := \"00\";"
    "x <= \"10\" after 1 ns, \"11\" after 2 ns, \"01\" after 3 ns;"
    "wait on x'delayed(1 ns)(4 downto 4) for 4 ns;
    assert now = 3 ns severity failure;"

/-- A change to the valid flag must not wake a process waiting for data. -/
private def delayedRecord : Case :=
  design "delayedRecord"
    "type packet is record
    valid : bit;
    data : bit_vector(7 downto 6);
  end record;
  signal x : packet := ('0', \"00\");"
    "x <= ('1', \"00\") after 1 ns, ('1', \"01\") after 2 ns;"
    "wait on x'delayed(1 ns).data(6) for 4 ns;
    assert now = 3 ns and x'delayed(1 ns).data = \"01\" severity failure;
    assert x'delayed(1 ns).valid'last_event = 1 ns severity failure;"

/-- Observe an explicit delayed copy of the same record. -/
private def delayedRecordControl : Case :=
  design "delayedRecordControl"
    "type packet is record
    valid : bit;
    data : bit_vector(7 downto 6);
  end record;
  signal x : packet := ('0', \"00\");
  signal copy : packet;"
    "x <= ('1', \"00\") after 1 ns, ('1', \"01\") after 2 ns;
  copy <= transport x after 1 ns;"
    "wait on copy.data(6) for 4 ns;
    assert now = 3 ns and copy.data = \"01\" severity failure;
    assert copy.valid'last_event = 1 ns severity failure;"

/-- Select the correct scalar across dimensions with opposite directions. -/
private def delayedMatrix : Case :=
  design "delayedMatrix"
    "type grid is array (1 to 2, 4 downto 3) of bit;
  signal x : grid := (\"00\", \"00\");"
    "x <= (\"10\", \"00\") after 1 ns, (\"10\", \"01\") after 2 ns;"
    "wait until rising_edge(x'delayed(1 ns)(2, 3)) for 4 ns;
    assert now = 3 ns and x'delayed(1 ns)(1, 4) = '1' severity failure;"

/-- Forward a delayed actual through open and constrained signal parameters. -/
private def delayedParameter : Case :=
  design "delayedParameter"
    "signal x : bit_vector(5 downto 4) := \"00\";
  subtype pair is bit_vector(7 to 8);

  procedure watch(signal item : in pair) is
  begin
    wait on item(8) for 5 ns;
    assert now = 3 ns and item(8)'event and item = \"11\" severity failure;
  end procedure;

  procedure forward(signal word : in bit_vector) is
  begin
    assert word'left = 5 and word'right = 4 severity failure;
    watch(word);
  end procedure;"
    "x <= \"10\" after 1 ns, \"11\" after 2 ns, \"01\" after 3 ns;"
    "forward(x'delayed(1 ns));"

/-- The delayed value has the bounds of its prefix, including a null prefix. -/
private def delayedBounds : Case :=
  design "delayedBounds"
    "signal x : bit_vector(5 downto 4) := \"00\";"
    "x <= \"10\" after 1 ns, \"11\" after 2 ns, \"01\" after 3 ns;"
    "assert x'delayed(1 ns)'length = 2 severity failure;
    assert x(4 downto 5)'delayed(1 ns)'length = 0 severity failure;"

/-- A null slice has no scalar history and must leave the next timer intact. -/
private def delayedNull : Case :=
  design "delayedNull"
    "signal x : bit_vector(5 downto 4) := \"00\";
  signal tick : bit;"
    "x <= \"10\" after 1 ns, \"11\" after 2 ns, \"01\" after 3 ns;
  tick <= '1' after 1 ns;"
    "assert x'delayed(1 ns)(4 downto 5)'length = 0 severity failure;
    assert x(4 downto 5)'delayed(1 ns)'length = 0 severity failure;
    wait until tick'delayed(1 ns) = '1' for 5 ns;
    assert now = 2 ns severity failure;"

/-- Read an empty delayed signal independently of its bound attributes. -/
private def delayedEmptyValue : Case :=
  design "delayedEmptyValue"
    "signal x : bit_vector(5 downto 4) := \"00\";
  signal tick : bit;"
    "x <= \"10\" after 1 ns, \"11\" after 2 ns, \"01\" after 3 ns;
  tick <= '1' after 1 ns;"
    "assert x'delayed(1 ns)(4 downto 5) = \"\" severity failure;
    assert x(4 downto 5)'delayed(1 ns) = \"\" severity failure;
    wait until tick'delayed(1 ns) = '1' for 5 ns;
    assert now = 2 ns severity failure;"

/-- Each zero-time delay advances by exactly one simulation cycle. -/
private def delayedDelta : Case :=
  design "delayedDelta"
    "signal x : bit_vector(5 downto 4) := \"00\";"
    "x <= \"11\" after 1 ns;"
    "wait for 1 ns;
    assert x'delayed(0 ns) = \"00\" severity failure;
    wait for 0 ns;
    assert x'delayed(0 ns)(4)'event and not x'event severity failure;
    assert x'delayed(0 ns)(4)'delayed(0 ns) = '0' severity failure;
    wait for 0 ns;
    assert x'delayed(0 ns)(4)'delayed(0 ns) = '1' severity failure;"

/-- A dynamic index cannot appear in an explicit sensitivity list. -/
private def dynamicSensitivity : Case :=
  design "dynamicSensitivity"
    "signal x : bit_vector(5 downto 4) := \"00\";
  signal idx : integer := 4;"
    "process(x'delayed(1 ns)(idx))
  begin
    null;
  end process;"
    "wait for 1 ns;"
    (expected := .reject "a sensitivity list requires a static signal name")

/-- Shared inputs for native simulation and the optional GHDL comparison. -/
def cases : List Case :=
  [delayedBit, delayedActivity, delayedActivityControl, delayedSlice, delayedSliceControl,
   delayedSliceWait, delayedRecord, delayedRecordControl, delayedMatrix, delayedParameter,
   delayedBounds, delayedNull, delayedEmptyValue, delayedDelta, dynamicSensitivity]

end LeanVHDLTest.Delayed
