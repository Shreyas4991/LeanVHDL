/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Records.PacketBuffer

/-!
# Record values in sequential simulation

Each bench checks one rule about field selection, record aggregates or
mixed array and record updates. Rejections must occur at the intended
stage. A syntax error, an unsupported feature or a missing completion
report cannot stand in for the expected result.
-/

namespace LeanVHDLTest.RecordTests

open LeanVHDL LeanVHDL.ResolvedCore

/-- Identify the stage and diagnostic required from a record bench. -/
inductive Outcome where
  /-- All assertions succeed and the process reaches its last statement. -/
  | complete
  /-- Analysis must reject this specific misuse of a record. -/
  | reject (reason : String)
  /-- An evaluated field value falls outside its declared subtype. -/
  | bounds

/-- A self-contained source shared by the native and GHDL runners. -/
structure Case where
  /-- Descriptive name used in failure messages. -/
  label : String
  /-- A complete design with top entity `bench`. -/
  source : String
  /-- Expected outcome under ordinary VHDL-2008 analysis and simulation. -/
  expected : Outcome

/-- Build a process with a final report to detect premature termination. -/
private def bench (label declarations statements : String) (expected := Outcome.complete) : Case :=
  {label, expected, source := s!"entity bench is
end entity;

architecture sim of bench is
begin
  process
    {declarations}
  begin
    {statements}
    report \"completed\";
    wait;
  end process;
end architecture;"}

/-- Two fields of one type allow grouped choices and whole-record comparisons. -/
private def pair : String :=
  "type pair is record
      x, y : integer;
    end record;
    variable p, q : pair;
    variable n : integer := 3;"

/-- Negative indices and descending payload bits distinguish indices from storage positions. -/
private def packet : String :=
  "type header is record
      tag : natural range 0 to 7;
      valid : bit;
    end record;
    type packet is record
      info : header;
      data : bit_vector(5 downto 2);
    end record;
    type memory is array (-1 to 1) of packet;
    variable rows : memory;
    variable i : integer := -1;"

/-- Examples of successful field accesses and phase-specific failures. -/
def cases : List Case := [
  bench "simple" pair
    "p := (y => 1, x => n);
    q := p;
    p.y := p.x + 2;
    assert p.x = 3 and p.y = 5;
    assert q = (3, 1);
    assert p /= q;",
  bench "choices" pair
    "p := (x | y => n);
    assert p = (3, 3);
    p := (n + 2, others => n);
    assert p = (5, 3);",
  bench "nested" packet
    "rows(i) := (data => \"0101\", info => (valid => '1', tag => i + 2));
    rows(1) := rows(i);
    rows(i).data(4 downto 3) := \"01\";
    rows(i).info.tag := 4;
    assert rows(i).info.tag = 4;
    assert rows(i).data = \"0011\";
    assert rows(1).data = \"0101\";
    assert rows(1).info.tag = 1;
    assert rows(0).info.valid = '0';",
  bench "copyback" (packet ++ "
    procedure set_bit(variable a : out bit) is
    begin
      wait for 1 ns;
      rows(-1).info.tag := 7;
      i := 1;
      a := '1';
    end procedure;")
    "set_bit(rows(i).data(4));
    assert rows(-1).data = \"0100\";
    assert rows(-1).info.tag = 7;
    assert rows(1).data = \"0000\";",
  bench "function" (pair ++ "
    function shift(v : pair) return pair is
    begin
      return (v.y, v.x + 1);
    end function;")
    "p := (4, 5);
    assert shift(p).y = 5;
    q := shift(p);
    assert q.x = 5 and q.y = 5;",
  bench "attribute" packet
    "assert rows(i).data'length = 4;
    assert rows(i).data'left = 5;
    assert rows(i).data'ascending = false;",
  bench "field-array" packet
    "rows(0).data(5 downto 3)(4) := '1';
    assert rows(0).data(4) = '1';",
  bench "record-return-array" (packet ++ "
    function make(v : natural) return packet is
    begin
      return ((v, '1'), \"1010\");
    end function;")
    "assert make(2).data(5) = '1';",
  bench "constraint" packet
    "rows(i).info.tag := i + 10;" .bounds,
  bench "mixed" "type small is range 0 to 3;
    type mixed is record a : integer; b : small; end record;
    variable v : mixed;"
    "v := (others => 1);" (.reject "same type"),
  bench "missing" pair
    "p := (y => n);" (.reject "does not cover"),
  bench "badfield" pair
    "p.z := 1;" (.reject "unknown record field"),
  bench "unknown" pair
    "p := (x => 1, z => n);" (.reject "unknown aggregate field"),
  bench "duplicate" pair
    "p := (x => 1, x => n);" (.reject "associated twice"),
  bench "shadow" (pair ++ "
    type other is record y, x : integer; end record;
    variable r : other;
    variable x : integer := 9;")
    "p := (2, 4);
    r := (3, x);
    assert r.x = x and p.x = 2 and r.y = 3;",
  bench "field-initializer" (pair ++ "
    constant c : pair := (5, 6);
    variable k : pair := c;")
    "k.x := c.y;
    assert k = (6, 6);
    assert c.x = 5;",
  bench "range" packet
    "for j in rows(i).data'range loop
      rows(i).data(j) := '1';
    end loop;
    assert rows(i).data = \"1111\";",
  bench "record-arg" (packet ++ "
    procedure set_packet(variable p : inout packet) is
    begin
      p.info.valid := '1';
      p.data := \"0011\";
    end procedure;")
    "set_packet(rows(i));
    assert rows(-1).data = \"0011\";
    assert rows(-1).info.valid = '1';
    assert rows(1).info.valid = '0';",
  bench "aggregate-constraint" packet
    "rows(i).info := (i + 11, '0');" .bounds,
  bench "nominal" (pair ++ "
    type other is record x, y : integer; end record;
    variable r : other;")
    "p := r;" (.reject "expected type"),
  bench "sameBase" "type limits is record
      a : natural;
      b : positive;
    end record;
    variable v : limits;
    variable n : integer := 5;"
    "v := (others => n);
    assert v.a = v.b;",
  bench "redundant" pair
    "p := (x => 1, y => 2, others => 3);" (.reject "redundant aggregate choice"),
  bench "frame" (pair ++ "
    procedure change(variable v : inout pair) is
      variable tmp : pair := (v.y, v.x);
    begin
      v := tmp;
    end procedure;")
    "p := (1, 2);
    change(p);
    assert p = (2, 1);
    change(p);
    assert p = (1, 2);",
  bench "nested-aggregate" (pair ++ "
    type table is array (0 to 1) of pair;
    variable rows : table;")
    "rows := ((n, n+1), (y => 10, x => n));
    assert rows(0).y = 4;
    assert rows(1).x = 3;"]

/-- Require a source diagnostic and rule out unrelated failures. -/
private def requireError (test : Case) (errors : Diagnostics) (reason : String) : IO Unit := do
  unless errors.any (fun e => e.origin.span.isSome && e.message.contains reason &&
      (e.code == .typeMismatch || e.code == .unresolvedName || e.code == .duplicate)) do
    throw (IO.userError s!"{test.label}: {repr errors}")

/-- Check each stage independently so a rejected program cannot pass by failing to parse. -/
def check (test : Case) : IO Unit := do
  let file ← IO.ofExcept (SourceFile.ofText "fixture.vhdl" test.source)
  let program ← match Semantic.Concurrent.analyzeFiles [file] with
    | .error errors =>
      if let .reject reason := test.expected then return ← requireError test errors reason
      throw (IO.userError (SourceFile.formatDiagnostics [file] test.label errors))
    | .ok program => pure program
  if let .reject reason := test.expected then
    throw (IO.userError s!"{test.label}: expected analysis error containing {reason}")
  let design ← IO.ofExcept ((Semantic.Concurrent.elaborateProgram program {entity := "bench"}).mapError
    (SourceFile.formatDiagnostics [file] test.label))
  match Simulation.run design, test.expected with
  | .error errors, .bounds => requireError test errors "violates its declared subtype"
  | .error errors, _ => throw (IO.userError (SourceFile.formatDiagnostics [file] test.label errors))
  | .ok trace, .complete =>
    unless !trace.hasErrors && trace.messages.map (·.text) == #["completed"] do
      throw (IO.userError s!"{test.label}: {repr trace.messages}")
  | .ok _, _ => throw (IO.userError s!"{test.label}: expected a bounds error")

/-- Check packet contents after both writes, invalidation and readback. -/
private def buffer : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.Records.PacketBuffer.source)
  let checkHistory (name : String) (expected : List Semantic.Value) : IO Unit := do
    let some history := trace.history name | throw (IO.userError s!"missing signal {name}")
    unless !trace.hasErrors && history.map Prod.snd == expected do
      throw (IO.userError s!"unexpected {name} history: {repr history}")
  checkHistory "tag" [.number 0, .number 2, .number 3, .number 2, .number 3]
  checkHistory "valid" [.enumeration 0, .enumeration 1, .enumeration 0, .enumeration 1]
  let bits (s : String) := Semantic.Value.array (s.toList.map fun c =>
    .enumeration (if c == '1' then 1 else 0))
  checkHistory "data_out" (["0000", "1010", "0101", "1010", "0101"].map bits)

/-- Run the record suite without an external simulator. -/
def run : IO Unit := do
  cases.forM check
  buffer
  IO.println s!"Passed {cases.length} record cases and packet buffer readback."

end LeanVHDLTest.RecordTests
