/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Contention
import LeanVHDLTest.Examples.LeanFiles.Handoff
import LeanVHDLTest.Examples.LeanFiles.Register
import LeanVHDLTest.Examples.LeanFiles.SharedBus.Bench

/-!
# Clocked and resolved signal tests

These tests compare full signal histories, including delta indices, with the
expected clock captures and bus transactions. Additional observers inside the
VHDL designs check what processes see before, during and after an update.
-/

namespace LeanVHDLTest.ClockedTests

open LeanVHDL LeanVHDL.ResolvedCore

/-- Fail at the first incorrect observation. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Compare every transition as a nanosecond, delta and displayed literal.
Keep delta expansion enabled so simultaneous changes cannot hide extra events. -/
private def check (result : Simulation.Trace) (path : String)
    (expected : List (Nat × Nat × String)) : IO Unit := do
  let view ← IO.ofExcept (Widgets.Waveform.ofTrace result (some path) (some true))
  let some row := view.rows[0]? | throw (IO.userError s!"missing {path}")
  let actual := row.samples.toList.map fun sample =>
    let tick := view.ticks[sample.tick]!
    (tick.timeFs, tick.delta, sample.value)
  let wanted := expected.map fun (ns, delta, value) =>
    (toString (Duration.of ns .ns).timeFs, delta, value)
  ensure (actual == wanted) s!"unexpected history for {path} in fs: {repr actual}"

/-- The register ignores falling edges and changes of data between edges. -/
private def captures : IO Unit := do
  let result ← IO.ofExcept (LeanVHDL.trace Examples.Register.source
    (limits := .untilTime (.of 20 .ns)))
  check result "q" [(0, 0, "00"), (5, 1, "01"), (15, 1, "10")]
  let wave ← IO.ofExcept (Widgets.Waveform.ofTrace result)
  ensure (wave.rows[0]?.any (·.binary) && wave.rows[1]?.any (!·.binary))
    "logic clocks and vector labels need distinct displays"
  let wire ← IO.ofExcept (LeanVHDL.trace Examples.Contention.source)
  check wire "wire" [(0, 0, "Z"), (2, 1, "0"), (4, 1, "X"), (6, 1, "1"), (8, 1, "Z")]

/-- Opposite clock edges drive and sample the same resolved inout bus.
Both imported ports and the top-level signals retain their source locations. -/
private def sharedBus : IO Unit := do
  let source := Examples.SharedBus.bench
  let device := Examples.SharedBus.transceiver
  let result ← IO.ofExcept (LeanVHDL.trace source (imports := [device])
    (limits := .untilTime (.of 40 .ns)))
  let driven := [(0, 0, "ZZZZ"), (5, 1, "1010"), (15, 1, "1XX0"),
    (25, 1, "1100"), (35, 1, "ZZZZ")]
  for path in ["lines", "bench.device_a.pins", "bench.device_b.pins"] do
    check result path driven
  for path in ["read_a", "read_b"] do
    check result path [(0, 0, "UUUU"), (10, 1, "1010"), (20, 1, "1XX0"),
      (30, 1, "1100"), (40, 1, "ZZZZ")]
  let top := Widgets.SourceDocument.ofTree source "file:///Bench.lean" ⟨0, 0⟩
  let child := Widgets.SourceDocument.ofTree device "file:///Transceiver.lean" ⟨0, 0⟩
  let view ← IO.ofExcept (Widgets.Waveform.ofTrace result
    (doc := some top) (imports := #[some child]))
  for (path, uri) in [("bench.lines", top.uri), ("bench.device_a.pins", child.uri)] do
    let row := view.rows.find? (·.path == path)
    ensure ((row.bind (·.location)).any (·.uri == uri)) s!"wrong source document for {path}"

set_option linter.style.emptyLine false in
/-- Weak edges count, unknown-to-high transitions do not. An unrelated input
of process(all) must not reuse an edge in a later delta. -/
private def edges : IO Unit := do
  let result ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    library ieee;
    use ieee.std_logic_1164.all;

    entity bench is
    end entity;

    architecture sim of bench is
      signal clk : std_logic := 'L';
      signal data : bit := '1';
      signal q, fell, bit_q : bit := '0';
    begin
      clk <= 'H' after 1 ns, 'L' after 2 ns, 'X' after 3 ns, '1' after 4 ns;
      process begin
        wait for 1 ns;
        data <= '0';
        wait;
      end process;
      process(all) begin
        if rising_edge(clk) then q <= data; end if;
      end process;
      process begin
        wait until falling_edge(clk);
        fell <= '1';
      end process;
      process begin
        wait until falling_edge(data);
        bit_q <= '1';
      end process;
    end;
  |]))
  check result "q" [(0, 0, "0"), (1, 1, "1")]
  check result "fell" [(0, 0, "0"), (2, 1, "1")]
  check result "bit_q" [(0, 0, "0"), (1, 2, "1")]

set_option linter.style.emptyLine false in
/-- No condition test occurs at entry. Explicit sensitivity excludes changes
of the predicate alone. Failed tests preserve the original absolute timeout. -/
private def waits : IO Unit := do
  let result ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    entity bench is
    end entity;

    architecture sim of bench is
      signal a, b, early, expired, gated : bit := '0';
    begin
      a <= '1' after 1 ns, '0' after 3 ns, '1' after 7 ns;
      b <= '1' after 2 ns;
      process begin
        wait until a = '0' for 9 ns;
        early <= '1';
        wait;
      end process;
      process begin
        wait on a until a = '1' and b = '1' for 5 ns;
        expired <= '1';
        wait;
      end process;
      process begin
        wait on a until b = '1';
        gated <= '1';
        wait;
      end process;
    end;
  |]))
  check result "early" [(0, 0, "0"), (3, 1, "1")]
  check result "expired" [(0, 0, "0"), (5, 1, "1")]
  check result "gated" [(0, 0, "0"), (3, 1, "1")]
  ensure (result.timeFs == (Duration.of 7 .ns).timeFs) "obsolete timeout survived a successful wait"

/-- Exchanging two drivers at once leaves the wire unchanged. Activity and
event history must distinguish the handoff even at the same physical time. -/
private def handoff : IO Unit := do
  let result ← IO.ofExcept (LeanVHDL.trace Examples.Handoff.source
    (limits := .untilTime (.of 4 .ns)))
  check result "wire" [(0, 0, "Z"), (1, 0, "0"), (3, 0, "Z")]
  check result "activity" [(0, 0, "false"), (1, 1, "true"), (4, 1, "false")]
  check result "changed" [(0, 0, "false"), (1, 1, "true"), (2, 1, "false"),
    (3, 1, "true"), (4, 1, "false")]

set_option linter.style.emptyLine false in
/-- The private driver value differs from the resolved value. A same-value
rewrite refreshes LAST_ACTIVE alone, and ACTIVE clears on the next delta. -/
private def history : IO Unit := do
  let result ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    library ieee;
    use ieee.std_logic_1164.all;

    entity bench is
    end entity;

    architecture sim of bench is
      signal wire : std_logic := 'Z';
      signal mine, prior : std_logic := 'U';
      signal age, idle : time := 0 ns;
      signal stale : boolean := false;
    begin
      wire <= '1' after 1 ns;
      process begin
        wire <= '0' after 1 ns, '0' after 2 ns;
        wait for 2 ns;
        mine <= wire'driving_value;
        prior <= wire'last_value;
        wait for 0 ns;
        stale <= wire'active or wire'event;
        wait for 1 ns;
        age <= wire'last_event;
        idle <= wire'last_active;
        wait;
      end process;
    end;
  |]))
  check result "wire" [(0, 0, "Z"), (1, 0, "X")]
  check result "mine" [(0, 0, "U"), (2, 1, "0")]
  check result "prior" [(0, 0, "U"), (2, 1, "Z")]
  check result "stale" [(0, 0, "false")]
  check result "age" [(0, 0, "0"), (3, 1, "2000000")]
  check result "idle" [(0, 0, "0"), (3, 1, "1000000")]

set_option linter.style.emptyLine false in
/-- Separate element drivers and a whole-vector driver resolve by position.
Element sensitivity ignores writes to the other bit. The previous vector
retains the unchanged high bit even though that bit changed earlier. -/
private def elements : IO Unit := do
  let result ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    library ieee;
    use ieee.std_logic_1164.all;

    entity bench is
    end entity;

    architecture sim of bench is
      signal pins, prior : std_logic_vector(1 downto 0) := "ZZ";
      signal observed : std_logic := 'Z';
    begin
      pins(1) <= '1' after 1 ns;
      pins(0) <= '0' after 2 ns;
      pins <= "Z1" after 3 ns;
      process begin
        wait on pins(0);
        observed <= pins(0);
        prior <= pins'last_value;
        wait;
      end process;
    end;
  |]))
  check result "pins" [(0, 0, "ZZ"), (1, 0, "1Z"), (2, 0, "10"), (3, 0, "1X")]
  check result "prior" [(0, 0, "ZZ"), (2, 1, "1Z")]
  check result "observed" [(0, 0, "Z"), (2, 1, "0")]

set_option linter.style.emptyLine false in
/-- Assignments between opposite directions preserve positional correspondence.
The Boolean edge is sampled directly, without an IEEE conversion. -/
private def directions : IO Unit := do
  let result ← IO.ofExcept (LeanVHDL.trace ([vhdl|
    library ieee;
    use ieee.std_logic_1164.all;

    entity bench is
    end entity;

    architecture sim of bench is
      signal clk : boolean := false;
      signal q : std_logic_vector(1 downto 0) := (others => '0');
      signal d : std_logic_vector(0 to 1) := "01";
    begin
      clk <= true after 2 ns;
      process(clk) begin
        if rising_edge(clk) then
          q <= not d;
        else
          q <= (others => '1');
        end if;
      end process;
    end;
  |]))
  check result "q" [(0, 0, "00"), (0, 1, "11"), (2, 1, "10")]

set_option linter.style.emptyLine false in
/-- Unresolved IEEE signals still reject multiple sources before execution. -/
private def unresolved : IO Unit := do
  let tree := ([vhdl|
    library ieee;
    use ieee.std_logic_1164.all;

    entity bench is
    end entity;

    architecture sim of bench is
      signal wire : std_ulogic;
    begin
      wire <= '0';
      wire <= '1';
    end;
  |])
  let .error [diagnostic] := Simulation.runFiles [{name := "conflict", tree}] {entity := "bench"}
    | throw (IO.userError "expected an unresolved driver conflict")
  ensure (diagnostic.code == .invalidDriver) s!"unexpected conflict diagnostic {repr diagnostic}"

/-- Run native checks for clock capture, wait conditions and resolution. -/
def run : IO Unit := do
  captures
  sharedBus
  edges
  waits
  handoff
  history
  elements
  directions
  unresolved
  IO.println "Clocked simulation tests passed for edges, waits, history and resolution."

end LeanVHDLTest.ClockedTests
