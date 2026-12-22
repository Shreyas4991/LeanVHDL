/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Verification.Scoreboard
import LeanVHDLTest.Simulation.Composite

/-!
# Simulation tests for object identity and lifetime

These benches exercise aliasing, independent file cursors, and the lifetime
of private variables across calls and process suspensions.
-/

namespace LeanVHDLTest.StorageTests

open LeanVHDL Composite

/-- Assigning an access value preserves identity. An allocator creates a new one. -/
private def aliases : Case :=
  bench "access-alias"
    "type ref is access integer;
    variable p : ref := new integer'(5);
    variable q : ref;"
    "q := p;
    q.all := 7;
    wait for 0 ns;
    assert p = q and p.all = 7;
    q := new integer'(7);
    assert p /= q;
    deallocate(p);
    deallocate(p);
    assert p = null and q.all = 7;"

/-- Recursive records depend on the incomplete type retaining nominal identity. -/
private def nodes : Case :=
  bench "access-recursive"
    "type node;
    type link is access node;
    type node is record
      data : integer;
      tail : link;
    end record;
    variable head : link;"
    "head := new node'(3, null);
    head := new node'(4, head);
    head.tail.data := 8;
    assert head.all.data = 4 and head.tail.all.data = 8;"

/-- A designated array retains its original direction and bounds. -/
private def arrays : Case :=
  bench "access-array"
    "type ref is access bit_vector;
    variable p : ref;"
    "p := new bit_vector(7 downto 4);
    for i in p.all'range loop
      if i = 6 then p(i) := '1'; end if;
    end loop;
    assert p.all'left = 7 and p.all = \"0100\";"

/-- File parameters borrow the caller's cursor. A failed reopen preserves it. -/
private def numbers : Case :=
  bench "file-integer"
    "type ints is file of integer;
    file f : ints open write_mode is \"items\";
    variable s : file_open_status;
    variable n : integer;
    procedure put(file out_file : ints; x : integer) is
    begin
      write(out_file, x);
    end procedure;"
    "put(f, 42);
    flush(f);
    assert endfile(f);
    file_close(f);
    file_open(f, \"items\", append_mode);
    write(f, 63);
    file_close(f);
    file_open(s, f, \"missing\");
    assert s = name_error;
    file_open(s, f, \"items\");
    assert s = open_ok and not endfile(f);
    read(f, n);
    assert n = 42;
    file_open(s, f, \"items\");
    assert s = status_error;
    read(f, n);
    assert n = 63 and endfile(f);
    file_close(f);
    file_close(f);"

/-- The length returned by READ includes the truncated part. -/
private def strings : Case :=
  bench "file-array"
    "type lines is file of string;
    file f : lines;
    variable v : string(1 to 3);
    variable n : natural;"
    "file_open(f, \"strings\", write_mode);
    write(f, string'(\"abcdef\"));
    file_close(f);
    file_open(f, \"strings\");
    read(f, v, n);
    assert v = \"abc\" and endfile(f);
    assert n = 6 report \"record length \" & integer'image(n);"

/-- Each counter owns its private state. A helper is visible only in its body. -/
private def counter : String :=
  "type counter is protected
      procedure add(n : integer);
      impure function value return integer;
    end protected counter;

    type counter is protected body
      variable total : integer := 0;
      procedure bump(n : integer) is
      begin
        total := total + n;
      end procedure;
      procedure add(n : integer) is
      begin
        bump(n);
      end procedure;
      impure function value return integer is
      begin
        return total;
      end function;
    end protected body counter;"

/-- A second process can observe a completed operation in a later delta. -/
private def counters : Case :=
  design "protected-counter" (counter ++ "
    shared variable a, b : counter;")
    "process
    begin
      a.add(3);
      wait;
    end process;"
    "b.add(7);
    wait for 0 ns;
    a.add(2);
    assert a.value = 5 and b.value = 7;"

/-- Shared scalar variables were permitted by earlier VHDL editions. -/
private def sharedScalar : Case :=
  design "shared-integer" "shared variable n : integer;" "" ""
    (expected := .reject "a shared variable requires a protected type")

/-- The selected heap field is writable through an ordinary INOUT formal. -/
private def procedureTarget : Case :=
  bench "access-parameter"
    "type ref is access integer;
    variable p : ref := new integer'(4);
    procedure increase(variable v : inout integer) is
    begin
      v := v + 1;
    end procedure;"
    "increase(p.all);
    assert p.all = 5;"

/-- An alias cannot silently refer to a subsequently allocated object. -/
private def dangling : Case :=
  {bench "access-dangling"
    "type ref is access integer;
    variable p : ref := new integer'(5);
    variable q : ref;"
    "q := p;
    deallocate(p);
    p := new integer'(6);
    assert q.all = 5;" (.bounds "deallocated object") with expectedCode := some .invalidBinding}

/-- Null always belongs to an access subtype, a mismatched array does not. -/
private def constrained : Case :=
  bench "access-constraint"
    "type ref is access bit_vector;
    subtype pair is ref(1 downto 0);
    variable p : pair := null;"
    "p := new bit_vector(2 downto 0);" (.bounds "designated value violates")

/-- Each call owns a fresh local protected instance. A formal borrows it. -/
private def localCounter : Case :=
  bench "protected-local" (counter ++ "
    procedure increment(variable c : inout counter) is
    begin
      c.add(1);
    end procedure;
    procedure tick is
      variable c : counter;
    begin
      increment(c);
      assert c.value = 1;
    end procedure;")
    "tick;
    tick;"

/-- A private helper cannot be called by selecting the public object. -/
private def hidden : Case :=
  design "protected-private" (counter ++ "
    shared variable a : counter;") "" "a.bump(1);"
    (expected := .reject "unknown source declaration")

/-- A public method may not expose access values. -/
private def publicAccess : Case :=
  design "protected-access"
    "type ref is access integer;
    type bad is protected
      procedure set_value(variable x : in ref);
    end protected;
    type bad is protected body
      procedure set_value(variable x : in ref) is
      begin
        null;
      end procedure;
    end protected body;" "" ""
    (expected := .reject "public protected methods")

/-- A method cannot release its receiver to the scheduler mid-operation. -/
private def sleeping : Case :=
  {design "protected-wait"
    "type bad is protected
      procedure pause;
    end protected;
    type bad is protected body
      procedure pause is
      begin
        wait for 1 ns;
      end procedure;
    end protected body;" "" ""
    (expected := .reject "wait is not permitted") with expectedCode := some .invalidCore}

/-- A file is opened on each invocation and closed even on early return. -/
private def localFile : Case :=
  bench "file-local"
    "type ints is file of integer;
    file f : ints;
    variable n : integer;
    procedure put(x : integer) is
      file dest : ints open append_mode is \"local\";
    begin
      write(dest, x);
      return;
    end procedure;"
    "put(3);
    put(9);
    file_open(f, \"local\");
    read(f, n);
    assert n = 3;
    read(f, n);
    assert n = 9 and endfile(f);"

/-- A short read preserves the tail of the target and reports the full record length. -/
private def shortRead : Case :=
  bench "file-short"
    "type lines is file of string;
    file f : lines open write_mode is \"lines\";
    variable n : natural;
    variable v : string(1 to 4) := \"abcd\";"
    "write(f, string'(\"xy\"));
    file_close(f);
    file_open(f, \"lines\");
    read(f, v, n);
    assert v = \"xycd\" and n = 2;"

/-- Named input, TEE output and a protected object declared in a package. -/
private def scoreboard : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace Examples.Scoreboard.source
    (limits := {files := Examples.Scoreboard.samples}))
  let lines ← IO.ofExcept (trace.textFile "totals.txt")
  unless lines == #["4", "3", "8"] && trace.outputLines == lines && !trace.hasErrors do
    throw (IO.userError s!"unexpected scoreboard records {repr lines}")

/-- Independent designs, each starting with empty storage. -/
def cases : List Case := [
  aliases, nodes, arrays, procedureTarget, dangling, constrained,
  numbers, strings, shortRead, localFile, counters, localCounter, sharedScalar,
  hidden, publicAccess, sleeping]

/-- Run all object lifetime and file transfer checks. -/
def run : IO Unit := do
  cases.forM check
  scoreboard
  IO.println s!"Passed {cases.length + 1} object storage cases."

end LeanVHDLTest.StorageTests
