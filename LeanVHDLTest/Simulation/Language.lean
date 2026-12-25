/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Evaluate
import LeanVHDLTest.Simulation.ArrayAssociations
import LeanVHDLTest.Simulation.Declarations
import LeanVHDLTest.Simulation.PortBounds
import LeanVHDLTest.Simulation.ScalarText

/-!
# VHDL-2008 language regressions

Each positive design reports completion after checking its own outputs.
Negative probes must reach the intended diagnostic with a source location.
The source strings can also be fed to an independent analyzer.
-/

namespace LeanVHDLTest.LanguageTests

open LeanVHDL ResolvedCore

/-- Wrap declarations and statements in a single self-checking process. -/
private def bench (declarations statements : String) : String :=
  s!"library ieee; use ieee.std_logic_1164.all;

entity bench is
end entity;

architecture rtl of bench is
begin
  process
    {declarations}
  begin
    {statements}
    report \"completed\";
    wait;
  end process;
end architecture;"

/-- Exercise the ordinary character type as well as binary and logic arrays. -/
private def literals := bench
  r#"constant a : bit_vector := 8SX"F";
    constant b : bit_vector := D"1_0";
    constant c : bit_vector := 0UB"0";
    constant d : bit_vector := D"0";
    constant e : string := O"Z_z";"#
  r#"assert a = "11111111" and b = "1010" severity failure;
    assert a'left = 0 and a'right = 7 and c'length = 0 and d'length = 0 severity failure;
    assert e = "ZZZzzz" and 3SX"F" = bit_vector'("111") severity failure;
    assert bit_vector'(8X"F") = "00001111" and bit_vector'(X"F") = "1111" severity failure;
    assert bit_vector'(1_0ux"f") = "0000001111" severity failure;
    assert bit_vector'(3UX"7") = "111" and bit_vector'(5SO"7") = "11111" severity failure;
    assert std_logic_vector'(5SB"Z1") = "ZZZZ1" severity failure;
    assert bit_vector'(5D"15") = "01111" and bit_vector'(3UO"7") = "111" severity failure;"#

/-- Keep the immediate and delayed results independent so a failed variable
assignment cannot mask a working sequential signal assignment. -/
private def matching := r#"library ieee; use ieee.std_logic_1164.all;

entity bench is
end entity;

architecture sim of bench is
  signal sel : std_logic_vector(1 downto 0) := "H0";
  signal a, b : bit;
begin
  with sel select? a <= transport '1' after 2 ns when "1-", '0' when others;
  process
    variable tmp : bit;
  begin
    with sel select? tmp := '1' when "1-", '0' when others;
    with sel select? b <= '1' when "-0", '0' when others;
    case? sel is
      when "1-" => null;
      when others => assert false severity failure;
    end case?;
    wait for 1 ns;
    assert a = '0' and b = '1' severity failure;
    wait for 1 ns;
    assert a = '1' severity failure;
    sel <= "Z0";
    wait for 1 ns;
    assert a = '0' severity failure;
    assert tmp = '1' report "wildcard missed" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Implicitly declared matching operations govern dispatch, even if an
overloaded operator would produce a different result. -/
private def cases := bench
  r#"function "?=" (a, b : std_ulogic) return std_ulogic is
    begin
      return '0';
    end function;
    variable x : std_ulogic := 'H';
    variable y : bit := '1';
    variable z : bit_vector(0 to 1) := "01";"#
  r#"case? x is
      when '1' => null;
      when others => assert false severity failure;
    end case?;
    case x is
      when '1' => assert false severity failure;
      when others => null;
    end case;
    case? y is
      when '0' to '1' => null;
    end case?;
    case? z is
      when "00" | "10" | "11" => assert false severity failure;
      when "01" => null;
    end case?;"#

/-- Library visibility, a selected hidden type, object views, and attribute
values must survive a nested declaration with the same spelling. -/
private def names := r#"package defs is
  constant initial : integer := 6;
end package;

use work.all;

entity bench is
  type color is (red, blue);
end entity;

architecture sim of bench is
  signal s : bit_vector(1 downto 0) := "00";
  alias low_bit is s(0);
  attribute width : integer;
  attribute width of s : signal is defs.initial;
  constant n : integer := s'width;
begin
  process
    type color is (green, yellow);
    variable x : bench.color := red;
    constant word : string := "Hello";
    alias letter : character is word(2);
    variable v : bit_vector(0 to 2) := "000";
    alias middle : bit is v(1);
  begin
    middle := '1';
    low_bit <= '1';
    wait for 1 ns;
    assert letter = 'e' and n = 6 and s'width = 6 severity failure;
    assert x = red and v = "010" and s = "01" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A reference in an instance must not accidentally select its sibling. -/
private def externalNames := r#"entity child is
  generic (n : integer);
  port (i : in bit);
  attribute value_at : integer;
  attribute value_at of i : signal is n + 1;
end entity;

architecture rtl of child is
  signal copy : bit := '0';
begin
  copy <= i;
  process
  begin
    assert i'value_at = n + 1 severity failure;
    wait;
  end process;
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  signal flag : bit := '0';
  alias local_flag is <<signal .bench.flag : bit>>;
begin
  u : entity work.child generic map (4) port map (flag);
  v : entity work.child generic map (8) port map ('0');
  g : for k in 0 to 1 generate
    signal a : bit := '1';
  begin
    a <= <<signal ^.flag : bit>>;
  end generate;
  process
    alias observed is <<signal u.copy : bit>>;
  begin
    local_flag <= '1';
    wait for 1 ns;
    assert observed = '1' and <<signal .bench.v.copy : bit>> = '0' severity failure;
    assert <<constant u.n : integer>> = 4 severity failure;
    assert <<signal .bench.g(1).a : bit>> = '1' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Use the same matching function during elaboration and after time zero. -/
private def functionCases := r#"library ieee; use ieee.std_logic_1164.all;

entity bench is
end entity;

architecture rtl of bench is
  function high_pair(v:std_logic_vector) return bit is
  begin
    case? v is
      when "1-" => return '1';
      when others => return '0';
    end case?;
  end function;
  constant y : bit := high_pair("11");
begin
  process
  begin
    assert y = '1' and high_pair("00") = '0' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A package-qualified view can reindex a shared signal in both directions. -/
private def packagePaths := r#"package data is
  signal q : bit_vector(2 downto 1) := "10";
  constant c : integer := 42;
end package;

entity bench is
end entity;

architecture rtl of bench is
  alias a is <<signal @work.data.q : bit_vector(1 to 2)>>;
begin
  process
  begin
    assert a(1) = '1' and a'left = 1 severity failure;
    assert <<constant @work.data.c : integer>> = 42 severity failure;
    a(2) <= '1';
    wait for 1 ns;
    assert work.data.q = "11" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Test the stored specification value after its source signal changes. -/
private def attributes := r#"entity bench is
end entity;

architecture rtl of bench is
  signal BusData : bit_vector(2 downto 0) := "110";
  subtype word is BusData'subtype;
  subtype digit is word'element;
  attribute sampled : bit;
  attribute sampled of BusData : signal is BusData(1);
  attribute tags : string;
  attribute tags of BusData : signal is "abc";
  alias first is BusData(2);
begin
  check: process
    variable tmp : word := "010";
    variable val : digit := '0';
  begin
    BusData <= "000";
    wait for 1 ns;
    assert BusData'sampled = '1' and BusData'tags(2) = 'b' severity failure;
    assert tmp(1) = '1' and val = '0' and first = '0' severity failure;
    assert BusData'simple_name = "busdata" severity failure;
    assert first'simple_name = "first" severity failure;
    assert BusData'path_name = ":bench:busdata" severity failure;
    assert BusData'instance_name = ":bench(rtl):busdata" severity failure;
    assert tmp'path_name = ":bench:check:tmp" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The non-digit 8 is a character in an octal bit string. -/
private def octalCharacter := bench
  r#"constant text : string := O"8_z";"#
  r#"assert text = "888zzz" severity failure;"#

/-- Keep scalar dispatch observable even if a compiler fails on BIT_VECTOR. -/
private def weakLevel := bench "variable x : std_ulogic := 'H';"
  r#"case? x is
      when '1' => null;
      when others => assert false report "weak level missed" severity failure;
    end case?;"#

/-- Ordinary and matching selections on a binary scalar should agree. -/
private def binary := r#"entity bench is
end entity;

architecture rtl of bench is
  signal sel, a, b, c, d : bit := '0';
begin
  with sel select a <= '1' when '0', '0' when others;
  with sel select? b <= '1' when '0', '0' when others;
  process
    variable m, n : bit;
  begin
    with sel select c <= '1' when '0', '0' when others;
    with sel select? d <= '1' when '0', '0' when others;
    with sel select m := '1' when '0', '0' when others;
    with sel select? n := '1' when '0', '0' when others;
    case sel is
      when '0' => null;
      when others => assert false severity failure;
    end case;
    case? sel is
      when '0' => null;
      when others => assert false severity failure;
    end case?;
    assert m = '1' and n = '1' severity failure;
    wait for 1 ns;
    assert a = '1' and b = '1' and c = '1' and d = '1' severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Resolve all three leaves twice, once at initialization and once
when the two process drivers commit their first updates. -/
private def resolution := r#"entity bench is
end entity;

architecture rtl of bench is
  function combine(x : bit_vector) return bit is
  begin
    assert false report "resolved" severity note;
    return x(0) or x(1);
  end function;
  type pair is record
    x : bit;
    y : bit_vector(1 downto 0);
  end record;
  type pairs is array (0 to 0) of pair;
  subtype bus_type is ((y (combine), x combine)) pairs;
  signal data : bus_type;
begin
  data(0) <= ('1', "01");
  data(0) <= ('0', "10");
  process
  begin
    wait for 1 ns;
    assert data(0).x = '1' and data(0).y = "11" severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Type definitions accept independently typed endpoints of the same
numeric class. Named slices keep their nominal index type. -/
private def bounds := bench
  r#"type lo is range 1 to 5;
    type hi is range 6 to 10;
    type union_range is range lo'low to hi'high;
    type distance is range lo'low to hi'high units mm; end units;
    type row is array (lo range <>) of bit;
    variable data : row(lo) := "10001";
    type matrix is array (1 to 4, 5 downto 2) of bit;
    type dimension is range matrix'range(2);"#
  r#"assert data(lo) = "10001" and dimension'left = 5 severity failure;
    assert union_range'high = 10 and distance'high = 10 mm severity failure;"#

/-- Named sources for native tests and optional independent comparisons. -/
def designs : List (String × String) :=
  [("binary", binary), ("weak", weakLevel), ("octal", octalCharacter),
   ("literals", literals), ("matching", matching), ("cases", cases),
   ("names", names), ("external", externalNames), ("attributes", attributes),
   ("packagePaths", packagePaths), ("functionCases", functionCases),
   ("bounds", bounds), ("resolution", resolution)] ++ declarationDesigns ++ portBoundDesigns ++
   [("dynamicSequence", dynamicSequence), ("dynamicTarget", dynamicTarget),
    ("dynamicChoice", dynamicChoice), ("sequenceOnce", sequenceOnce),
    ("openPortRange", openPortRange), ("genericIndex", genericIndex),
    ("scalarText", scalarText), ("scalarRanges", scalarRanges),
    ("realText", realText), ("realExponent", realExponent),
    ("writeFormat", writeFormat)]

/-- The entity's type WORK hides the implicit library in its architecture
(tc902). A two-dimensional alias inherits each index range (§6.6.2). -/
private def inherited := r#"entity bench is
  type work is (red, blue);
end entity;

architecture rtl of bench is
  type matrix is array (integer range <>, integer range <>) of bit;
begin
  process
    variable colour : work := red;
    variable values : matrix(1 to 2, 4 downto 3) := ("00", "00");
    alias v : matrix is values;
  begin
    v(2, 3) := '1';
    assert values(2, 3) = '1' and colour = red severity failure;
    assert v'left(1) = 1 and v'right(2) = 3 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Check the diagnostic rather than accepting an unrelated elaboration error. -/
private def check (label source : String) (failure : Option String := none) : IO Unit := do
  let file ← IO.ofExcept (SourceFile.ofText (label ++ ".vhdl") source)
  match Simulation.runFiles [file] {entity := top label}, failure with
  | .ok trace, none =>
    if label == "resolution" then
      let emitted := trace.messages.filter (·.text == "resolved")
      unless emitted.map (·.instant.delta) == #[0, 0, 0, 1, 1, 1] &&
          emitted.all (fun m => m.process.isNone && m.kind == .assertion && m.severity == .note) do
        throw (IO.userError s!"incorrect resolver diagnostics {repr emitted}")
    if label == "interfaceInitial" then
      let emitted := trace.messages.filter (·.process.isNone)
      let paths := #["bench", "bench.first", "bench.first", "bench", "bench.second"]
      unless emitted.map (·.path) == paths && emitted.all (·.instant == {}) do
        throw (IO.userError s!"unexpected interface report owners {repr emitted}")
    let expected := match label with
      | "resolution" => Array.replicate 6 "resolved"
      | "packageInitial" => #["seed initialized", "register initialized"]
      | "sequenceOnce" => #["evaluated"]
      | "interfaceInitial" => #["1", "2", "12", "3", "13"]
      | "initialReports" => #["building", "checked"]
      | _ => #[]
    unless !trace.hasErrors && trace.messages.map (·.text) == expected.push "completed" do
      throw (IO.userError s!"{label} unexpected messages {repr trace.messages}")
  | .error errors, some reason =>
    unless errors.any (fun e => e.origin.span.isSome && e.message.contains reason) do
      throw (IO.userError s!"{label} expected {reason}, got {repr errors}")
  | .ok _, some reason => throw (IO.userError s!"{label} expected {reason}")
  | .error errors, none => throw (IO.userError (SourceFile.formatDiagnostics [file] label errors))

/-- Rejected choices, irreversible truncation and invalid object views. -/
private def negatives : IO Unit := do
  let tooLong := dynamicChoice.replace "1 to x'length => x" "1 to x'length + 1 => x"
  check "longSequence" tooLong (some "array association length differs from its choice")
  let tooShort := dynamicTarget.replace "x'length + 1 downto" "x'length downto"
  check "shortTarget" tooShort (some "too many positional elements")
  for text in [r#"3UX"F""#, r#"3SX"4""#] do
    check "truncation" (bench s!"constant a : bit_vector := {text};" "null;") (some "discard")
  check "decimal" (bench r#"constant a : bit_vector := D"A";"# "null;") (some "decimal")
  check "exponentWidth" (bench r#"constant a : bit_vector := 1E1X"0";"# "null;") (some "invalid bit string")
  check "large" (bench r#"constant a : bit_vector := 999999999X"1";"# "null;") (some "resource")
  let selector := "variable s : std_logic_vector(1 downto 0);"
  for (choices, reason) in [
      (r#""0-" | "-1""#, "overlapping"), (r#""1-" | "H-""#, "overlapping"),
      (r#""XX""#, "no legal"), (r#""0""#, "subtype")] do
    check "choice" (bench selector s!"case? s is when {choices} => null; when others => null; end case?;")
      (some reason)
  check "coverage" (bench "variable s : bit;" "case? s is when '0' => null; end case?;") (some "cover")
  check "wrong_type" (bench "variable s : integer;" "case? s is when others => null; end case?;")
    (some "matching requires")
  check "dash" (bench "variable s : std_logic := '-';" "case? s is when others => null; end case?;")
    (some "contains '-'")
  check "bounds" (bench "variable i : natural; alias a : integer is i;" "null;") (some "bounds")
  check "class" (bench "alias a is <<constant .bench.flag : bit>>;" "null;" |>.replace
    "architecture rtl of bench is" "architecture rtl of bench is\n  signal flag : bit;") (some "class")
  check "signature" (bench "alias a : bit is <<signal .bench.flag : bit>>;" "null;")
    (some "already specifies")
  check "premature" (externalNames.replace "alias local_flag is <<signal .bench.flag"
    "alias local_flag is <<signal .bench.u.copy") (some "not yet elaborated")
  check "differentRoot" (externalNames.replace ".bench.flag" ".other.flag") (some "root entity")
  check "externalLength" (packagePaths.replace "1 to 2" "1 to 3") (some "bounds mismatch")
  check "unmatchedWidth" (functionCases.replace "high_pair(\"00\")" "high_pair(\"000\")")
    (some "lengths differ")
  check "duplicateField" (resolution.replace "x combine" "x combine, x combine") (some "duplicate resolution")
  check "unknownField" (resolution.replace "x combine" "z combine") (some "unknown resolution field")
  check "mixedBounds" (bench "type bad is range 1 to 2.0;" "null;") (some "numeric class")
  check "unitValue" (bench "constant n : integer := bench;" "null;") (some "does not denote a value")
  check "contextHeader" "library ieee; context invalid is end context;" (some "empty context clause")
  check "contextWork" "context invalid is library work; end context;" (some "WORK cannot")
  check "missing" (bench "alias a is <<signal .bench.absent : bit>>;" "null;") (some "unavailable")

/-- Enforce group membership and the special access rules of LINKAGE. -/
private def declarations : IO Unit := do
  check "unknownField" (compositeConstraints.replace "packet(payload(3" "packet(unknown(3")
    (some "unknown record field")
  check "duplicateField" (compositeConstraints.replace "packet(payload(3" "packet(payload(1 to 4), payload(3")
    (some "duplicate record field")
  check "fixedTwice" (compositeConstraints.replace "nibbles(1 to 2)" "nibbles(1 to 2)(0 to 3)")
    (some "already constrained")
  check "dynamicEvent" (matching.replace "variable tmp" "variable i : integer := 0; variable tmp"
    |>.replace "assert tmp = '1'" "assert sel(i)'event") (some "static signal name")
  let driving := (passiveCall.replace "x : in bit" "x : inout bit").replace
    "assert x = '0' severity failure;" "x <= '1';"
  check "changedResult" changedResult (some "does not conform")
  check "activeEntity" driving (some "must be passive")
  let clash := (literalProfiles.replace "function select_type(x : real)"
    "type counter is range 0 to 10;\n  function select_type(x : counter)")
  check "ambiguousLiteral" clash (some "overload")
  check "groupClass" (groups.replace "(signal, signal <>)" "(variable, signal <>)")
    (some "group constituent")
  check "groupSize" (groups.replace "(signal, signal <>)" "(signal)")
    (some "group size")
  check "groupAttribute" (groups.replace "signals (b, a)" "signals (b'event, a)")
    (some "attribute name")
  check "linkageWrite" (linkage.replace "report" "b <= '1'; report") (some "linkage port")
  check "linkageRead" (linkage.replace "process\n  begin"
    "process\n    variable copy : bit := b;\n  begin") (some "linkage port")
  check "linkageWrongMode" (linkage.replace "x : linkage" "x : in") (some "linkage port")

/-- A wider assignment target must not suppress a prefix constraint error.
Both the operand and the result of a discrete step require checking. -/
private def checkScalarRanges : IO Unit := do
  for (label, source) in invalidCallRanges do
    check label source (some "outside scalar subtype")
  for (label, source) in invalidScalarRanges do
    check label source (some "prefix subtype")
  check "genericRange" (scalarRanges.replace "top : integer := 4" "top : integer := 3")
    (some "prefix subtype")

/-- Reusing the access variable must leave an earlier alias dangling.
Freeing a null pointer is legal, but reading through one is an error. -/
private def invalidHeapReads : IO Unit := do
  let released := heapInitial.replace "return result;"
    "p := new integer'(3); return alias_p.all;"
  check "releasedInitializer" released (some "deallocated object")
  let nullAccess := heapInitial.replace "return result;" "return p.all;"
  check "nullInitializer" nullAccess (some "null access value")

/-- Reusing an elaborated design starts with a fresh copy of the private
fields and heap. No mutation from the first process may reach a later run. -/
private def replayProtected : IO Unit := do
  let file ← IO.ofExcept (SourceFile.ofText "protectedHeap.vhd" protectedHeap)
  let checked ← IO.ofExcept ((Semantic.Concurrent.elaborateFiles [file] {entity := "bench"}).mapError reprStr)
  for attempt in [1, 2] do
    let trace ← IO.ofExcept ((Simulation.run checked).mapError reprStr)
    unless !trace.hasErrors && trace.messages.map (·.text) == #["completed"] do
      throw (IO.userError s!"unexpected protected state on run {attempt}: {repr trace.messages}")

/-- A supplied file must be visible to the first declaration. An empty
input fails on the first read, before any process starts. -/
private def suppliedFile : IO Unit := do
  let file ← IO.ofExcept (SourceFile.ofText "supplied.vhd" suppliedRecords)
  let limits : Simulation.Limits := {files := [("samples", #[.number 11, .number 23])]}
  let trace ← IO.ofExcept ((Simulation.runFiles [file] {entity := "bench"} limits).mapError reprStr)
  unless !trace.hasErrors && trace.messages.map (·.text) == #["completed"] do
    throw (IO.userError s!"incorrect cursor in supplied file {repr trace.messages}")
  match Simulation.runFiles [file] {entity := "bench"} {files := [("samples", #[])]} with
  | .error errors =>
    unless errors.any (fun e => e.message.contains "READ at end of file" && e.origin.span.isSome) do
      throw (IO.userError s!"unexpected empty-file error {repr errors}")
  | .ok _ => throw (IO.userError "read from an empty file during initialization")

/-- A failing initializer stops before process activation. The two
messages retain their order, severity and lack of process identity. -/
private def initialCutoff : IO Unit := do
  let source := initialReports.replace "severity note" "severity failure"
  let file ← IO.ofExcept (SourceFile.ofText "cutoff.vhd" source)
  let .ok trace := Simulation.runFiles [file] {entity := "bench"}
    | throw (IO.userError "initializer failed before emitting its diagnostics")
  unless trace.completion == .severityLimit &&
      trace.messages.map (·.text) == #["building", "checked"] &&
      trace.messages.map (·.severity) == #[.note, .failure] &&
      trace.messages.all (fun m => m.process.isNone && m.instant == {} && m.origin.span.isSome) do
    throw (IO.userError s!"unexpected initializer trace {repr trace.messages}")

/-- Replaying the same elaborated design with different severity policies
must expose exactly the file effects through the chosen stopping point. -/
private def fileCutoff : IO Unit := do
  let file ← IO.ofExcept (SourceFile.ofText "cutoff.vhd" cutoffFile)
  let design ← IO.ofExcept ((Semantic.Concurrent.elaborateFiles [file] {entity := "bench"}
    {fileInputs := some {}}).mapError reprStr)
  for stop in [true, false, true] do
    let severity := if stop then some Simulation.Severity.failure else none
    let trace ← IO.ofExcept ((Simulation.run design {stopSeverity := severity}).mapError reprStr)
    let records ← IO.ofExcept (trace.textFile "words.txt")
    unless trace.completion == (if stop then .severityLimit else .quiescent) &&
        records == (if stop then #["11"] else #["11", "37"]) do
      throw (IO.userError s!"incorrect initializer file state at {repr trace.completion}: {records}")

/-- A later I/O error cannot override a failure that already stopped elaboration.
Disabling the cutoff exercises the same call through the failing open. -/
private def initializerInterruption : IO Unit := do
  let src := cutoffFile.replace "file_open(f, \"words.txt\", append_mode);"
    "file_open(f, \"absent.txt\", read_mode);"
  let file ← IO.ofExcept (SourceFile.ofText "interrupt.vhd" src)
  let trace ← IO.ofExcept ((Simulation.runFiles [file] {entity := "bench"}).mapError reprStr)
  unless trace.completion == .severityLimit && trace.messages.map (·.text) == #["stop here"] &&
      (← IO.ofExcept (trace.textFile "words.txt")) == #["11"] do
    throw (IO.userError "initializer ran beyond the severity cutoff")
  let .error errors := Simulation.runFiles [file] {entity := "bench"} {stopSeverity := none}
    | throw (IO.userError "missing file did not fail when continuing past FAILURE")
  unless errors.any (·.message.contains "NAME_ERROR") do
    throw (IO.userError s!"unexpected continuation error {repr errors}")

/-- A named range runs once. Each identifier in a multiple-object declaration
has a separate subtype indication when the constraint is written inline. -/
private def boundEffects : IO Unit := do
  for (decls, count) in [
      ("subtype word is bit_vector(width downto 0); subtype alias_t is word; signal r, q : alias_t;", 1),
      ("type word is array (width downto 0) of bit; signal r, q : word;", 1),
      ("signal r, q : bit_vector(width downto 0);", 2),
      ("signal r : bit_vector(width downto 0); signal q : bit_vector(width downto 0);", 2)] do
    let src := s!"entity bench is
end entity;

architecture rtl of bench is
  impure function width return integer is
  begin
    report \"evaluating width\";
    return 3;
  end function;
  {decls}
begin
  assert q'length = 4 and r'length = 4 severity failure;
end architecture;"
    let file ← IO.ofExcept (SourceFile.ofText "bounds.vhd" src)
    let trace ← IO.ofExcept ((Simulation.runFiles [file] {entity := "bench"}).mapError reprStr)
    unless trace.messages.toList.map (·.text) == List.replicate count "evaluating width" do
      throw (IO.userError s!"unexpected elaboration count for {decls}: {repr trace.messages}")

/-- A record field constraint belongs to the type, and a function's
constraint belongs to each activation. A recursive return must restore
the caller's bounds in both evaluation paths. -/
private def activationBounds : IO Unit := do
  let src := r#"entity bench is
end entity;

architecture rtl of bench is
  impure function measure(n : natural) return natural is
  begin
    report integer'image(n);
    return n;
  end function;

  type packet is record
    data : bit_vector(measure(3) downto 0);
  end record;
  signal a, b : packet;

  impure function count(n : natural) return natural is
    subtype word is bit_vector(measure(n) downto 0);
    variable x, y : word;
  begin
    if n = 0 then return x'length + y'length; end if;
    return count(n-1) + x'length + y'length;
  end function;
  constant total : natural := count(2);
begin
  process
  begin
    assert a.data'length = 4 and b.data'length = 4 severity failure;
    assert total = 12 and count(1) = 6 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#
  let file ← IO.ofExcept (SourceFile.ofText "activation.vhd" src)
  let trace ← IO.ofExcept ((Simulation.runFiles [file] {entity := "bench"}).mapError reprStr)
  unless trace.messages.map (·.text) == #["3", "2", "1", "0", "1", "0", "completed"] do
    throw (IO.userError s!"incorrect bounds in recursive activations: {repr trace.messages}")

/-- The binary projection of "1-" must depend only on the high input bit. -/
private def decoder : IO Unit := do
  let file ← IO.ofExcept (SourceFile.ofText "decoder.vhdl" r#"library ieee; use ieee.std_logic_1164.all;

entity decoder is
  port (x : in std_logic_vector(1 downto 0); q : out std_logic);
end entity;

architecture rtl of decoder is
begin
  with x select? q <= '1' when "1-", '0' when others;
end architecture;"#)
  let verilog ← IO.ofExcept (LeanVHDL.synthesize file.tree)
  unless verilog.contains "module decoder" do throw (IO.userError "missing decoder module")
  for x in ["00", "01", "10", "11"] do
    let y ← IO.ofExcept (LeanVHDL.evaluate file.tree x)
    unless y == (x.take 1).toString do throw (IO.userError s!"decoder {x} produced {y}")

/-- These are invalid even if the simulator could guess a missing constraint
from the actual value. Keep the specific reason for every rejection. -/
def invalidConversionDesigns : List (String × String × String) :=
  [("missingParameterBounds", missingParameterBounds, "constrain every open index range"),
   ("conflictingBounds", conflictingBounds, "different index ranges"),
   ("unconnectedOutput", unconnectedOutput, "must be connected"),
   ("missingResultBounds", missingResultBounds, "constrain every open index range"),
   ("signalInput", fixedInput.replace "bits(b :" "bits(signal b :", "constant parameter"),
   ("signalOutput", fixedInout.replace "high(b :" "high(signal b :", "matching formal conversion"),
   ("lateTemplateMask", nestedTemplate.replace "  constant mask : bit := bit'val(n mod 2);\n" ""
      |>.replace "  end package body;" "  end package body;\n  constant mask : bit := bit'val(n mod 2);",
    "unknown source declaration")]

/-- A conversion must preserve the same coverage, source and static-name
checks as a direct association. -/
private def invalidPortMaps : IO Unit := do
  for (label, source, diagnostic) in invalidConversionDesigns do
    check label source (some diagnostic)
  check "nonstaticPortIndex" nonstaticPortIndex (some "locally static name")
  check "duplicateConverted" (selectedOutputs.replace "q(low)" "q(3)")
    (some "overlapping")
  check "missingConverted" (selectedOutputs.replace "      q(2) => middle,\n" "")
    (some "cover the complete formal")
  check "twoConvertedDrivers" (selectedOutputs.replace "high(q(3)) => b" "high(q(3)) => a")
    (some "multiple sources")
  let dynamic := selectedOutputs.replace "signal a, b : boolean;"
    "signal a, b : boolean; signal i : natural := 0; signal flags : boolean_vector(0 to 1);"
  check "dynamicConverted" (dynamic.replace "high(q(3)) => b" "high(q(3)) => flags(i)")
    (some "static signal name")
  let split := selectedInout.replace "      feedback => copy\n" ""
    |>.replace "      high(q(2)) => encode(flags(1))," "      feedback => copy,\n      high(q(2)) => encode(flags(1))"
  check "splitConverted" split (some "consecutive")

/-- A conversion can interrupt an update. Its report belongs to the caller
instance and the simulator must not execute a second invocation after failure. -/
private def conversionCutoff : IO Unit := do
  let source := conversionEffects.replace "calls.increment;"
    "calls.increment; assert calls.count < 2 report \"conversion stopped\" severity failure;"
  let file ← IO.ofExcept (SourceFile.ofText "conversionCutoff.vhd" source)
  let trace ← IO.ofExcept ((Simulation.runFiles [file] {entity := "bench"}).mapError reprStr)
  let [message] := trace.messages.toList | throw (IO.userError "expected one conversion assertion")
  unless trace.completion == .severityLimit && message.process.isNone && message.path == "bench" &&
      message.text == "conversion stopped" && message.instant.timeFs == 2000000 do
    throw (IO.userError s!"incorrect conversion cutoff {repr trace.messages}")

/-- Private declarations are visible at the nested body only after their
declaration. They never become members of the public package instance. -/
private def packageVisibility : IO Unit := do
  let leaked := nestedPackageBody.replace "assert a =" "assert small.mask = '1' and a ="
  check "privateMask" leaked (some "unknown source declaration")
  let late := nestedPackageBody.replace "  constant mask : bit := '1';\n" ""
    |>.replace "  end package body;" "  end package body;\n  constant mask : bit := '1';"
  check "lateMask" late (some "unknown source declaration")

/-- Run all language probes as part of the native sequential suite. -/
def run : IO Unit := do
  for (label, source) in designs do check label source
  check "inherited" inherited
  check "latin" (bench "variable Étage : integer := 7;" "assert étage = 7 severity failure;")
  negatives
  declarations
  invalidFormats
  checkScalarRanges
  invalidHeapReads
  invalidPortMaps
  packageVisibility
  conversionCutoff
  replayProtected
  suppliedFile
  initialCutoff
  fileCutoff
  initializerInterruption
  boundEffects
  activationBounds
  decoder

end LeanVHDLTest.LanguageTests
