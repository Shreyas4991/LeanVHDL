/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.LaneSelector.Bench
import LeanVHDLTest.Simulation.Composite

/-!
# Composite signal and port tests

These benches exercise complete records and arrays alongside independent
field drivers, dynamic selectors and whole-array resolution. The lane
selector also checks the rows consumed by Infoview and the two exports.
-/

namespace LeanVHDLTest.SignalTests

open LeanVHDL Composite

/-- Include an explicit completion report after every successful check. -/
private def design (label declarations concurrent statements : String)
    (header := "") (expected := Outcome.complete) : Case :=
  let prelude := if header.isEmpty then "" else header ++ "\n\n"
  {label, expected, source := prelude ++ s!"entity bench is
end entity;

architecture sim of bench is
    {declarations}
begin
    {concurrent}

  process
  begin
    {statements}
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- The output formal changes direction and both index origins. -/
private def gridPort : String :=
  "package arrays is
  type grid is array (integer range <>, integer range <>) of bit;
end package;

use work.arrays.all;

entity pass_grid is
  port (x : in grid; y : out grid(2 downto 1, 6 downto 5));
end entity;

architecture rtl of pass_grid is
begin
  y <= x;
end architecture;

use work.arrays.all;"

/-- Preserve the constant half of an individually associated input when
the other half is driven by an implicit assignment. -/
private def inputPort (label actual : String) (expected : Outcome) : Case :=
  design label "signal a : bit_vector(1 downto 0) := \"10\";
    signal addr : integer range 0 to 1 := 0;
    signal b : bit_vector(0 to 1);"
    s!"u : entity work.forward port map (x(0) => '1', x(1) => {actual}, y => b);
    addr <= 1 after 3 ns;"
    "wait for 1 ns;
    assert b = \"10\";
    wait for 3 ns;
    assert b = \"11\";"
    (header := "entity forward is
  port (x : in bit_vector(0 to 1); y : out bit_vector(1 downto 0));
end entity;

architecture rtl of forward is
begin
  y <= x;
end architecture;")
    (expected := expected)

/-- Assigning through a reversed output formal still creates a driver
for both positions of the actual in the calling process. -/
private def mark (label other : String) (expected : Outcome) : Case :=
  design label "signal s : bit_vector(3 downto 2);
    procedure mark(signal v : out bit_vector(0 to 1)) is
    begin
      v(1) <= '1';
    end procedure;"
    other "mark(s);
    wait for 1 ns;
    assert s = \"01\";" (expected := expected)

/-- The optional comparison suite uses exactly these sources. -/
def cases : List Case := [
  design "guarded-transport"
    "signal guard : boolean := false;
    signal d : bit := '1';
    signal q : bit := '0';"
    "guard <= true after 1 ns, false after 2 ns, true after 6 ns;
    d <= '0' after 3 ns;
    q <= guarded transport d after 3 ns;"
    "wait for 3500 ps;
    assert q = '0' severity failure;
    wait for 1 ns;
    assert q = '1' severity failure;
    wait for 3 ns;
    assert q = '1' severity failure;
    wait for 2 ns;
    assert q = '0' severity failure;",
  design "guarded-selection"
    "signal guard : boolean := false;
    signal choose : bit := '0';
    signal a, b : bit := '0';"
    "guard <= true after 2 ns, false after 4 ns;
    choose <= '1' after 3 ns, '0' after 5 ns;
    a <= guarded '1' when choose = '0' else '0';
    with choose select b <= guarded '1' when '0', '0' when '1';"
    "wait for 1 ns;
    assert a = '0' and b = '0' severity failure;
    wait for 1500 ps;
    assert a = '1' and b = '1' severity failure;
    wait for 1 ns;
    assert a = '0' and b = '0' severity failure;
    wait for 2 ns;
    assert a = '0' and b = '0' severity failure;",
  design "alias-driver"
    "signal a : bit_vector(3 downto 0);
    alias v : bit_vector(5 to 8) is a;"
    "v(5) <= '1';
    a(0) <= '1';"
    "wait for 1 ns;
    assert a = \"1001\" and v(8) = '1';",
  design "matrix"
    "type grid is array (2 downto 1, -1 to 0) of bit;
    signal cell : grid := (\"10\", \"01\");"
    "cell <= transport (\"01\", \"10\") after 1 ns, (\"10\", \"00\") after 3 ns;"
    "wait for 1 ns;
    assert cell'event and cell(2, 0) = '1';
    assert cell'last_value = (\"10\", \"01\");
    wait for 2 ns;
    assert cell(1, -1) = '0' and cell(2, -1) = '1';",
  design "dynamic"
    "type item is record
      flag : bit;
      data : bit_vector(2 downto 0);
    end record;
    type ram is array (2 downto 1) of item;
    signal words : ram;
    signal addr : integer range 1 to 2 := 2;
    signal readback : bit_vector(2 downto 0);"
    "readback <= words(addr).data;
    addr <= 1 after 1 ns;"
    "words(addr).data <= \"101\" after 3 ns;
    wait for 2 ns;
    words(addr).data <= \"011\";
    wait for 2 ns;
    assert readback = \"011\" and words(2).data = \"101\";
    assert words(1).flag = '0';",
  design "slices"
    "type banks is array (1 to 3) of bit_vector(2 downto 0);
    signal mem : banks;"
    ""
    "for i in 1 to 2 loop
      mem(i to i + 1) <= (\"100\", \"010\");
      wait for 1 ns;
    end loop;
    assert mem = (\"100\", \"100\", \"010\");",
  design "split"
    "type rec is record
      a : bit;
      b : bit_vector(1 downto 0);
    end record;
    signal s, copy : rec;"
    "s.a <= '1' after 1 ns;
    s.b(0) <= '1' after 2 ns;
    s.b(1) <= '1' after 3 ns;
    copy <= s'delayed(1 ns);"
    "wait on s.b(0);
    assert now = 2 ns and s'last_value = ('1', \"00\");
    assert s.b'active and not s.a'event;
    wait for 3 ns;
    assert copy = ('1', \"11\");",
  design "procedure"
    "type pair is record
      a, b : bit;
    end record;
    signal s : pair;
    procedure write_pair(signal x : out pair) is
    begin
      x.a <= '1';
      x.b <= '1' after 1 ns;
    end procedure;"
    ""
    "write_pair(s);
    wait for 2 ns;
    assert s'driving_value = ('1', '1');",
  design "resolved"
    "type packet is record
      tag : bit;
      bus_value : std_logic_vector(1 downto 0);
    end record;
    signal s : packet;"
    "s.tag <= '1';
    s.bus_value <= \"01\";
    s.bus_value(1) <= '1', 'Z' after 2 ns;"
    "wait for 1 ns;
    assert s.tag = '1' and s.bus_value = \"X1\";
    wait for 2 ns;
    assert s.bus_value = \"01\";"
    (header := "library ieee; use ieee.std_logic_1164.all;"),
  design "group"
    "subtype word is bit_vector(1 downto 0);
    type words is array (positive range <>) of word;
    function combine(a : words) return word is
    begin
      return a(1) or a(2);
    end function;
    signal s : combine word;"
    "s <= \"01\";
    s <= \"10\" after 2 ns;"
    "wait for 1 ns;
    assert s = \"01\";
    wait for 2 ns;
    assert s = \"11\";",
  design "null"
    "type empty is array (2 to 1) of integer;
    type packet is record
      nothing : empty;
      data : bit_vector(0 to 1);
    end record;
    signal x, y : packet;"
    "x.data <= \"11\" after 1 ns;
    y <= x;"
    "wait for 2 ns;
    assert x = y and y.data = \"11\";",
  design "enum"
    "type phase is (red, green, blue);
    type samples is array (phase) of integer;
    signal counts : samples := (1, 2, 3);"
    "counts(green) <= 7 after 2 ns;"
    "wait on counts;
    assert counts = (1, 7, 3);",
  design "incomplete"
    "subtype word is bit_vector(1 downto 0);
    type words is array (positive range <>) of word;
    function combine(a : words) return word is
    begin
      return \"11\";
    end function;
    signal s : combine word;"
    "s(1) <= '1';"
    "wait for 1 ns;"
    (expected := .drivers "must drive every scalar subelement" "missing drivers for subelement"),
  design "range"
    "type grid is array (0 to 1, 0 to 1) of bit;
    signal cell : grid;
    signal col : integer := 2;"
    ""
    "cell(0, col) <= '1';"
    (expected := .bounds "value violates its declared subtype"),
  mark "rebase" "" .complete,
  design "matrix-port"
    "signal a : grid(3 downto 2, 1 to 2) := (\"10\", \"01\");
    signal b : grid(0 to 1, 0 to 1);"
    "mux : entity work.pass_grid port map (a, b);
    a(2, 1) <= '1' after 3 ns;"
    "wait for 1 ns;
    assert b = (\"10\", \"01\");
    wait for 3 ns;
    assert b(1, 0) = '1';"
    (header := gridPort),
  inputPort "parts-port" "inertial a(addr)" .complete,
  mark "procedure-conflict" "s(3) <= '0';" (.drivers "multiple sources" "several sources for unresolved signal"),
  inputPort "nonstatic-port" "a(addr)" (.reject "signal port actual requires a static name"),
  inputPort "expr-port" "a(addr) xor '0'" .complete]

/-- Check the whole object and its sparse field histories independently.
A change to the validity flag must never generate a data sample. -/
private def lanes : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.LaneSelector.bench
    (imports := [Examples.LaneSelector.selector]))
  let some history := trace.history "result" | throw (IO.userError "missing result")
  unless history.length == 5 && history.all (fun (_, v) => v matches .record [_, .array _]) do
    throw (IO.userError "lost packet events or field boundaries")
  let rows ← IO.ofExcept trace.waveforms
  let some data := rows.history "result.data" | throw (IO.userError "missing packet data")
  unless data.map (·.1.timeFs) == [0, 1000000, 6000000, 16000000] &&
      rows.history "bench.inputs(3).data" == rows.history "bench.mux.inputs(0).data" &&
      (rows.history "bench.inputs(3).data").isSome do
    throw (IO.userError "incorrect data history or reversed port association")
  let view ← IO.ofExcept (Widgets.Waveform.ofTrace trace (some "result") (interactive := true))
  let [flag, payload] := view.rows.toList | throw (IO.userError "expected two packet rows")
  unless flag.binary && flag.samples.map (·.value) == #["0", "1", "0", "1"] &&
      payload.samples.map (·.value) == #["0000", "1010", "0101", "1100"] &&
      payload.vectorRange == some ⟨3, 0, false⟩ do
    throw (IO.userError "incorrect packet rows in the interactive waveform")
  let one ← IO.ofExcept (Widgets.Waveform.ofTrace trace (some "bench.result.data"))
  let vcd ← IO.ofExcept trace.toVcd
  unless one.rows.size == 1 && vcd.contains "result.data" && vcd.contains "[3:0]" &&
      trace.jsonText.contains "\"fields\"" && trace.jsonText.contains "\".data\"" do
    throw (IO.userError "missing packet metadata in waveform or export")

/-- Run every bench without an external simulator. -/
def run : IO Unit := do
  cases.forM check
  lanes
  IO.println s!"Passed {cases.length} composite signal cases and lane selector waveforms."

end LeanVHDLTest.SignalTests
