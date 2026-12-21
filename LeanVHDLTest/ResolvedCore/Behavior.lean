/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Elab
import LeanVHDL.ResolvedCore.Semantic.Behavior.Analyze
import LeanVHDLTest.ResolvedCore.Fixtures

/-!
# Sequential behavior tests

This suite checks the typed bodies of processes and subprograms. Its examples cover calls,
loops, waits and delayed assignments, including cases where a procedure call indirectly
suspends a process.
-/

namespace LeanVHDL.ResolvedCore.BehaviorTests
open VHDLFrontEnd Semantic Semantic.Behavior

/-- Report the failed invariant as a test failure. -/
private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- Unwrap a successful analysis or include its diagnostics in the test failure. -/
private def must (value : Result α) : IO α :=
  match value with | .ok value => pure value | .error errors => throw (IO.userError (reprStr errors))

/-- Parse a fixture separately so syntax errors cannot satisfy semantic rejection tests. -/
private def file (source : String) : IO SourceFile := do
  match parse .design source with
  | .ok tree => return {name := "behavior.vhdl", tree}
  | .error error => throw (IO.userError (error.format source))

/-- Place the fixture in an architecture with a known declaration context. -/
private def design (declarations body : String) (sensitivity : String := "") : String :=
  "
  entity t is
    port (i : in bit; q : out bit);
  end;

  architecture a of t is signal clock : bit := '0'; " ++
  s!"begin stimulus : process {sensitivity} {declarations} begin {body} end process; end;"

/-- Require a checked program for a process with the supplied declarations and body. -/
private def accept (declarations body : String) (sensitivity : String := "") : IO Program := do
  let checked ← must (Behavior.analyzeFiles [← file (design declarations body sensitivity)])
  return checked.program

/-- Require the behavioral analyzer to reject a parsed process. -/
private def reject (declarations body : String) (sensitivity : String := "") : IO Unit := do
  let source ← file (design declarations body sensitivity)
  match Behavior.analyzeFiles [source] with
  | .ok _ => throw (IO.userError s!"unexpected acceptance: {source.tree.source}")
  | .error _ => pure ()

/-- Declarations shared by the sequential statement examples. -/
private def declarations := "
  type phase is (idle, sample, correct);
  variable state : phase := idle;
  variable count : integer := 0;
  variable bits : bit_vector(3 downto 0) := \"0000\";
  procedure increment(variable x : inout integer; amount : integer := 1) is
  begin x := x + amount; end procedure;
  function twice(x : integer) return integer is begin return 2*x; end;
"

/-- Check suspension and transaction metadata in analyzed statement bodies. -/
private def sequential : IO Program := do
  let result ← accept declarations "
    increment(count);
    increment(amount => 2, x => count);
    count := twice(count);
    bits(1) := '1';
    if count > 4 then count := 0; elsif count = 4 then count := 2; else null; end if;
    case state is
      when idle => state := sample;
      when sample => state := correct;
      when correct => state := idle;
    end case;
    for value in phase loop
      state := value;
    end loop;
    for index in bits'range loop
      bits(index) := '0';
    end loop;
    for index in bits'reverse_range loop
      null;
    end loop;
    outer_loop : for j in 1 to 3 loop
      while count < j loop
        count := count + 1;
        next when count = 1;
        exit outer_loop when count > 2;
      end loop;
    end loop outer_loop;
    with state select count := 0 when idle, 1 when sample, 2 when correct;
    with state select q <= '0' when idle | sample, '1' when correct;
    q <= transport '0' after 1 ns, '1' after 2 ns;
    q <= reject 500 ps inertial '1' after 1 ns;
    q <= '1' when state = sample else '0';
    count := 1 when state = sample else 2;
    wait on clock until clock = '1' for 5 ns;
    assert count >= 0 report \"count\" severity failure;
    report \"complete\" severity note;
    wait;
  "
  ensure (result.bodies.size == 3) "process and two subprogram bodies were not analyzed"
  ensure (!result.pendingConcurrent.isEmpty) "concurrent regions were silently marked analyzed"
  return result

/-- Reject illegal fixtures during the intended stage of analysis. -/
private def rejections : IO Unit := do
  reject "" "i := '1';"
  reject "" "i <= '1';"
  reject "constant c : integer := 0;" "c := 1;"
  reject "variable x : integer := 0;" "x := true;"
  reject "" "return;"
  reject "" "wait;" "(i)"
  reject "procedure pause is begin wait for 1 ns; end;" "pause;" "(i)"
  reject "procedure pause is begin wait for 1 ns; end; alias delay is pause [];" "delay;" "(i)"
  reject "procedure put(x : out bit); alias write_bit is put [bit];" "write_bit('0');"
  reject "function bad return integer is begin wait; return 1; end;" "wait;"
  reject "function bad return integer is begin return true; end;" "wait;"
  reject "procedure bad is begin return 1; end;" "wait;"
  reject declarations "increment(3); wait;"
  reject declarations "increment(bits); wait;"
  reject declarations "twice(count); wait;"
  reject "function bad return bit is begin return i; end;" "wait;"
  reject "function bad return bit is variable captured : bit := i; begin return captured; end;" "wait;"
  reject "procedure bad(constant x : out integer) is begin null; end;" "wait;"
  reject "function bad return bit is begin q <= i; return i; end;" "wait;"
  reject "procedure write_external is begin q <= '1'; end; function bad return bit is begin write_external; return '1'; end;" "wait;"
  reject "" "q <= null;"
  reject "" "named_loop : loop null; end loop wrong;"
  reject "" "loop null; end loop absent;"
  reject "" "exit;"
  reject "" "loop exit absent; end loop;"
  reject "" "wait on q(1);"
  reject "" "wait until 1;"
  reject "" "wait for -1 ns;"
  reject "" "q <= '1' after -1 ns;"
  reject "" "q <= '0' after 2 ns, '1' after 1 ns;"
  reject "" "q <= reject 2 ns inertial '1' after 1 ns;"
  reject "" "assert 1;"
  reject "" "report 1;"
  reject declarations "case state is when idle => null; when idle => null; when others => null; end case;"
  reject declarations "case state is when idle => null; when sample => null; end case;"
  reject declarations "case state is when others => null; when idle => null; end case;"

/-- Check sequential statements, suspension rules and malformed bodies. -/
def run : IO Unit := do
  let _ ← must (Behavior.analyzeFiles Fixtures.bench)
  let postponed ← file "
    entity t is
    end;

    architecture a of t is begin p : postponed process begin wait; end postponed process p; end;"
  let postponed ← must (Behavior.analyzeFiles [postponed])
  ensure (postponed.program.bodies.any (fun body => match body.owner with | .process_ true _ => true | _ => false)) "postponed process metadata was lost"
  let result ← sequential
  -- §9.2.9 supplies the implicit BIT condition operator only in a condition.
  let _ ← accept "" "wait until i; assert i;"
  let _ ← accept "" "if '1' then null; end if; while '1' and '0' loop null; end loop;"
  let _ ← accept "" "while not '0' loop exit when i; end loop;"
  let _ ← accept "function pick return boolean is begin return true; end;
    function pick return bit is begin return '0'; end;" "assert pick;"
  reject "variable b : boolean;" "b := i;"
  let _ ← accept "type drivers is array(natural range <>) of bit;
    function choose(x : drivers) return bit is begin return x(x'left); end;
    subtype wire is choose bit; variable temporary : wire := '0';" "wait;"
  let _ ← accept "impure function read_and_drive return bit is begin q <= i; return i; end;" "wait;"
  let _ ← accept "" "q <= force '1'; q <= release; wait;"
  rejections
  let general ← must (Behavior.analyzeFiles Fixtures.scopes)
  ensure (general.program.bodies.size == 3) "declaration-scope example has missing function/process bodies"
  let _ ← must (Behavior.analyzeFiles Fixtures.types)
  for node in [StatementNode.next_ ⟨9999⟩ none, .return_ none, .assignVariable {type := Builtin.integer, term := .literal (.number 0)} {type := Builtin.integer, term := .literal (.number 1)}] do
    let bodies := result.bodies.map fun body => match body.owner with
      | .process_ .. => {body with statements := [{origin := body.origin, node}]}
      | _ => body
    match validateProgram {result with bodies} with
    | .error _ => pure ()
    | .ok _ => throw (IO.userError "validator accepted malformed statement")
  let corrupted := {result with bodies := #[]}
  match validateProgram corrupted with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "validator accepted missing bodies")
  IO.println "Behavior tests passed: processes, subprograms, loops, cases, calls, waits, transactions, assertions, diagnostics, and coverage validation."

end LeanVHDL.ResolvedCore.BehaviorTests
