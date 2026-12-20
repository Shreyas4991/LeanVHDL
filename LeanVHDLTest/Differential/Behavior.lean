/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Ghdl
import LeanVHDL.ResolvedCore.Semantic.Behavior.Analyze

/-!
# Comparing sequential behavior analysis

These process fixtures cover suspension, subprogram effects, assignment targets,
loop control, case choices and waveform syntax. Each case records the required
acceptance decision for both analyzers.
-/

namespace LeanVHDLTest.Differential.Behavior

/-- Build a process with the specified sensitivity list, local declarations and body. -/
private def processCase (label : String) (expected : Expectation)
    (sensitivity decls statements : String) : Fixture :=
  {label, expected, source :=
    "
    entity t is
      port (i : in bit; q : out bit);
    end;

    architecture a of t is begin " ++
    s!"process {sensitivity} {decls} begin {statements} end process; end;"}

/-- Positive and negative fixtures in stable reporting order. -/
private def cases : List Fixture := [
  processCase "process wait" .accept "" "" "wait;",
  processCase "sensitive process" .accept "(i)" "" "q <= i;",
  processCase "wait in sensitive process" .reject "(i)" "" "wait;",
  processCase "indirect wait" .reject "(i)" "procedure pause is begin wait for 1 ns; end;"
    "pause;",
  processCase "procedure wait" .accept "" "procedure pause is begin wait for 1 ns; end;"
    "pause; wait;",
  processCase "function wait" .reject "" "function f return bit is begin wait; return '1'; end;"
    "wait;",
  processCase "pure capture" .reject "" "function f return bit is begin return i; end;" "wait;",
  processCase "pure initializer capture" .reject ""
    "function f return bit is variable v : bit := i; begin return v; end;" "wait;",
  processCase "constant output formal" .reject ""
    "procedure p(constant x : out integer) is begin null; end;" "wait;",
  processCase "impure capture" .accept ""
    "impure function f return bit is begin q <= i; return i; end;" "wait;",
  processCase "indirect pure write" .reject ""
    "procedure p is begin q <= '1'; end; function f return bit is begin p; return '1'; \
      end;" "wait;",
  processCase "function result mismatch" .reject ""
    "function f return bit is begin return 1; end;" "wait;",
  processCase "procedure result" .reject "" "procedure p is begin return 1; end;" "wait;",
  processCase "return in process" .reject "" "" "return;",
  processCase "input assignment" .reject "" "" "i <= '1'; wait;",
  processCase "variable assignment" .accept "" "variable x : integer := 0;" "x := x+1; wait;",
  processCase "target class mismatch" .reject "" "variable x : integer := 0;" "x <= 1; wait;",
  processCase "named output actual" .accept ""
    "variable x : integer := 0; procedure p(variable y : inout integer; n : integer := \
      1) is begin y := y+n; end;" "p(n => 2, y => x); wait;",
  processCase "output actual literal" .reject ""
    "procedure p(variable y : out integer) is begin y := 1; end;" "p(1); wait;",
  processCase "labelled exit" .accept "" ""
    "outer_loop : for j in 1 to 3 loop loop exit outer_loop; end loop; end loop \
      outer_loop; wait;",
  processCase "bad end label" .reject "" "" "named_loop : loop null; end loop wrong; wait;",
  processCase "exit outside loop" .reject "" "" "exit; wait;",
  processCase "enumeration loop" .accept "" "type phase is (idle,active);"
    "for p in phase loop null; end loop; wait;",
  processCase "range attribute" .accept "" "variable v : bit_vector(3 downto 0);"
    "for j in v'reverse_range loop v(j) := '1'; end loop; wait;",
  processCase "case complete" .accept "" "variable v : bit;"
    "case v is when '0' => null; when '1' => null; end case; wait;",
  processCase "case overlap" .reject "" "variable v : bit;"
    "case v is when '0' => null; when '0' => null; when others => null; end case; wait;",
  processCase "case incomplete" .reject "" "variable v : bit;"
    "case v is when '0' => null; end case; wait;",
  processCase "array case complete" .accept "" "variable v : bit_vector(1 downto 0);"
    "case v is when \"00\" => null; when \"01\" => null; when \"10\" => null; when \"11\" => \
      null; end case; wait;",
  processCase "selected assignment" .accept "" "variable v : bit;"
    "with v select q <= '1' when '0', '0' when others; wait;",
  processCase "force/release" .accept "" "" "q <= force '1'; q <= release; wait;",
  processCase "null transaction" .reject "" "" "q <= null; wait;",
  processCase "transport waveform" .accept "" ""
    "q <= transport '0' after 1 ns, '1' after 2 ns; wait;",
  processCase "assert report" .accept "" ""
    "assert i = '1' report \"input\" severity warning; report \"done\" severity note; wait;"
]

/-- Compare LeanVHDL and GHDL on every fixture in this suite. -/
def run : IO Unit :=
  checkAnalysis "Behavior" cases LeanVHDL.ResolvedCore.Semantic.Behavior.analyzeFiles

end LeanVHDLTest.Differential.Behavior
