/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Sequential.ALU.Bench
import LeanVHDLTest.Examples.LeanFiles.Sequential.Controller
import LeanVHDLTest.Examples.LeanFiles.Sequential.Counter

/-!
# Regression tests for sequential VHDL execution

The suites observe process state through signal histories, including the
delta of each update. They exercise lifetime and copy-back rules across
waits, control transfers, function results and failures inside calls.
-/

namespace LeanVHDLTest.SequentialTests

open LeanVHDL LeanVHDL.ResolvedCore

/-- Check the complete history including initialization and every delta. -/
private def check (trace : Simulation.Trace) (name : String)
    (samples : List (Nat × Nat × Semantic.Value)) : IO Unit := do
  let expected := samples.map fun (ns, delta, value) =>
    (Simulation.Instant.mk (Duration.of ns .ns).timeFs delta, value)
  unless trace.history name == some expected do
    throw (IO.userError s!"unexpected {name} in fs: {repr (trace.history name)}")

/-- Decode binary words independently of the waveform renderer. -/
private def bits (word : String) : Semantic.Value :=
  .array (word.toList.map fun c => .enumeration (if c == '1' then 1 else 0))

/-- The state in a sensitized process and in a process with explicit waits
survives both suspension and the implicit restart at the end of the body. -/
private def examples : IO Unit := do
  let counter ← IO.ofExcept (LeanVHDL.trace Examples.Sequential.Counter.source
    (limits := .untilTime (.of 50 .ns)))
  check counter "count" [(0, 0, .number 0), (5, 1, .number 1), (15, 1, .number 2),
    (25, 1, .number 3), (35, 1, .number 0), (45, 1, .number 1)]
  check counter "carry" [(0, 0, .enumeration 0), (35, 1, .enumeration 1), (45, 1, .enumeration 0)]
  let controller ← IO.ofExcept (LeanVHDL.trace Examples.Sequential.Controller.source
    (limits := .untilTime (.of 40 .ns)))
  check controller "busy" [(0, 0, .enumeration 0), (5, 1, .enumeration 1), (25, 1, .enumeration 0)]
  check controller "ack" [(0, 0, .enumeration 0), (25, 1, .enumeration 1), (35, 1, .enumeration 0)]
  let alu ← IO.ofExcept (LeanVHDL.trace Examples.Sequential.ALU.bench
    (imports := [Examples.Sequential.ALU.operations]))
  check alu "result" [(0, 0, bits "0000"), (0, 1, bits "0001"), (2, 1, bits "1111"),
    (4, 1, bits "0110"), (6, 1, bits "1000"), (8, 1, bits "0011")]

set_option linter.style.emptyLine false in
/-- A variable update is immediate. The signal assigned from it keeps its
old value throughout the activation. Case and variable reads wake process(all). -/
private def dispatch : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal sel, x, y, previous : integer := 0;
    begin
      sel <= 2 after 1 ns, 4 after 3 ns, 7 after 4 ns, 9 after 5 ns;
      x <= 10 after 2 ns;
      process(all)
        variable v : integer;
      begin
        case sel is
          when 1 to 3 => v := x + 1;
          when 4 | 6 => v := 20;
          when 8 downto 7 => v := 30;
          when others => v := 0;
        end case;
        y <= v;
      end process;
      process(sel) begin
        previous <= y;
      end process;
    end architecture;
  |]))
  check trace "y" [(0, 0, .number 0), (1, 1, .number 1), (2, 1, .number 11),
    (3, 1, .number 20), (4, 1, .number 30), (5, 1, .number 0)]
  check trace "previous" [(0, 0, .number 0), (3, 1, .number 11), (4, 1, .number 20),
    (5, 1, .number 30)]

set_option linter.style.emptyLine false in
/-- A suspended procedure keeps its own variables. A captured input retains
the old value while a signal formal sees the change at 1 ns. An early return
must copy the inout and out values back, skipping the final assignment. -/
private def suspendedCall : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x : integer := 1;
      signal result, sampled : integer := 0;
    begin
      x <= 5 after 1 ns;
      process
        variable n : integer := 2;
        variable observed : integer;
        procedure update(variable total : inout integer; variable q : out integer;
                         signal live : in integer; saved : integer) is
          constant base : integer := saved + 1;
          variable amount : integer := base + 1;
        begin
          wait for 2 ns;
          total := total + amount;
          q := live;
          if live > 0 then return; end if;
          total := 99;
        end procedure;
      begin
        update(n, observed, x, x);
        result <= n;
        sampled <= observed;
        update(n, observed, x, x);
        result <= n;
        wait;
      end process;
    end architecture;
  |]))
  check trace "result" [(0, 0, .number 0), (2, 1, .number 5), (4, 1, .number 12)]
  check trace "sampled" [(0, 0, .number 0), (2, 1, .number 5)]

set_option linter.style.emptyLine false in
/-- Leaving a nested loop discards its indices without reverting the
accumulated value. Named associations and omitted defaults bind by position. -/
private def loops : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal result : integer := 0;
    begin
      process
        variable n : integer := 0;
        procedure add(variable x : inout integer; amount : integer := 1) is
        begin
          x := x + amount;
        end procedure;
      begin
        outer_loop: for i in 1 to 4 loop
          for j in 1 to 3 loop
            next when j = 1;
            exit outer_loop when i = 3;
            add(amount => i, x => n);
            wait for 1 ns;
          end loop;
        end loop outer_loop;
        add(n);
        result <= n;
        wait;
      end process;
    end architecture;
  |]))
  check trace "result" [(0, 0, .number 0), (4, 1, .number 7)]

set_option linter.style.emptyLine false in
/-- Preserve the actual bounds of unconstrained formals. Slice assignment
reads the entire source before overwriting overlapping elements. An indexed
output actual designates the element chosen before the procedure suspends. -/
private def vectors : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal index_now : integer := 5;
      signal result : bit_vector(4 to 7) := "0000";
      signal high_bit : bit;
      function first(x : bit_vector) return bit is
      begin
        return x(x'left);
      end function;
    begin
      index_now <= 7 after 1 ns;
      process
        variable data : bit_vector(4 to 7) := "1001";
        procedure clear(variable item : out bit) is
        begin
          wait for 2 ns;
          item := '0';
        end procedure;
      begin
        data(5 to 7) := data(4 to 6);
        result <= data;
        high_bit <= first(data);
        clear(data(index_now));
        result <= data;
        wait;
      end process;
    end architecture;
  |]))
  check trace "result" [(0, 0, bits "0000"), (0, 1, bits "1100"), (2, 1, bits "1000")]
  check trace "high_bit" [(0, 0, .enumeration 0), (0, 1, .enumeration 1)]

set_option linter.style.emptyLine false in
/-- An array case can have multiple choices. A signal used only by an exit
condition must still wake the enclosing process. -/
private def vectorCase : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal command : bit_vector(1 downto 0) := "01";
      signal stop_early : boolean := false;
      signal result : integer := 0;
    begin
      command <= "10" after 1 ns, "11" after 3 ns;
      stop_early <= true after 2 ns;
      process(all)
        variable total : integer;
      begin
        total := 0;
        case command is
          when "01" | "10" =>
            for i in 1 to 3 loop
              total := total + 1;
              exit when stop_early;
            end loop;
          when others => null;
        end case;
        result <= total;
      end process;
    end architecture;
  |]))
  check trace "result" [(0, 0, .number 0), (0, 1, .number 3),
    (2, 1, .number 1), (3, 1, .number 0)]

set_option linter.style.emptyLine false in
/-- Reevaluate the wait function on each event. Its local variable is
independent of the identically named process variable that the procedure updates. -/
private def lexicalScope : IO Unit := do
  let trace ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal data, result : integer := 0;
      function ready(value : integer) return boolean is
        variable n : integer := value + 1;
      begin
        return n > 2;
      end function;
    begin
      data <= 1 after 1 ns, 2 after 2 ns, 3 after 3 ns;
      process
        variable n : integer := 4;
        procedure accumulate is
        begin
          n := n + data;
        end procedure;
      begin
        wait until ready(data);
        accumulate;
        result <= n;
      end process;
    end architecture;
  |]))
  check trace "result" [(0, 0, .number 0), (2, 1, .number 6), (3, 1, .number 9)]

/-- Check a diagnostic and its source location, including failures at run time. -/
private def rejects (tree : VHDLFrontEnd.CST.Tree) (code : ErrorCode)
    (limits : Simulation.Limits := {}) : IO Unit := do
  let .error [d] := Simulation.runFiles [{name := "sequential", tree}] {entity := "bench"} limits
    | throw (IO.userError s!"expected {repr code}")
  unless d.code == code && d.origin.span.isSome do
    throw (IO.userError s!"expected {repr code} at the source, received {repr d}")

set_option linter.style.emptyLine false in
/-- Enforce the caller's subtype at copy-back and distinguish a function
that runs out of instructions from one that finishes without a result. -/
private def diagnostics : IO Unit := do
  rejects ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
    begin
      process
        variable x : integer range 0 to 3 := 2;
        procedure set_value(variable y : out integer) is
        begin
          y := 4;
        end procedure;
      begin
        set_value(x);
        wait;
      end process;
    end architecture;
  |]) .typeMismatch
  rejects ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x, y : integer := 0;
      function spin(n : integer) return integer is
      begin
        while n = 0 loop
          null;
        end loop;
        return n;
      end function;
    begin
      y <= spin(x);
    end architecture;
  |]) .executionLimit {maxStatements := 12}
  rejects ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal x, y : integer := 0;
      function incomplete(n : integer) return integer is
      begin
        if n > 0 then return n; end if;
      end function;
    begin
      y <= incomplete(x);
    end architecture;
  |]) .missingReturn

/-- Exercise native sequential execution without invoking an external simulator. -/
def run : IO Unit := do
  examples
  dispatch
  suspendedCall
  loops
  vectors
  vectorCase
  lexicalScope
  diagnostics
  IO.println "Sequential tests passed for process variables, case statements and subprograms."

end LeanVHDLTest.SequentialTests
