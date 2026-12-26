/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.VHDLFrontEnd.Elab
import LeanVHDL.CircuitIR.Netlist.Evaluate
import LeanVHDLTest.CircuitIR.Verilog
import LeanVHDLTest.CircuitIR.Synthesis
import LeanVHDLTest.CircuitIR.Resolved
import LeanVHDLTest.CircuitIR.Schematic

/-!
# Netlist extraction and structural Verilog tests

These tests check how VHDL hierarchy, port maps, generic constants and conditional
assignments translate into Boolean circuits. They exercise output defaults and signal
aliases and check the diagnostics for unsupported behavior. The Verilog
tests also verify the exported wiring and timing restrictions.

The file tests exercise the same evaluator as the `leanvhdl eval` command.
-/

namespace LeanVHDL.CircuitIR.Netlist.Tests
open ResolvedCore

/-- Report the failed invariant as a test failure. -/
private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- Unwrap a successful analysis or include its diagnostics in the test failure. -/
private def must (result : Result α) : IO α :=
  match result with
  | .ok value => pure value
  | .error errors => throw (IO.userError (reprStr errors))

/-- Parse, elaborate and extract the selected top for native and differential tests. -/
def compile (text : String) (top : String := "t") : IO Checked := do
  let file ← IO.ofExcept (SourceFile.ofText "rtl.vhdl" text)
  must (compileFiles [file] {entity := top})

/-- Require successful elaboration and the expected extraction diagnostic. -/
private def reject (text reason : String) : IO Unit := do
  let tree ← match VHDLFrontEnd.parse .design text with
    | .ok tree => pure tree
    | .error e => throw (IO.userError (e.format text))
  let checked ← must (Semantic.Concurrent.elaborateFiles
    [{name := "rejected.vhdl",tree}] {entity := "t"})
  match generate checked with
  | .error errors =>
    ensure (errors.any (fun e => (e.message.splitOn reason).length > 1))
      s!"wrong diagnostic for {reason}: {reprStr errors}"
  | .ok _ => throw (IO.userError s!"accepted unsupported {reason}")

/-- Check hierarchy routing, array order, generic specialization and conditional logic. -/
private def connections : IO Unit := do
  let p := (← compile "
    entity odd_name is
      port (A:in bit;Q:out bit);
    end;

    architecture impl of odd_name is begin Q<=not A;end;

    entity t is
      port (a,b:in bit;q:out bit);
    end;

    architecture rtl of t is signal x:bit;begin
      u:entity work.odd_name(impl) port map(Q=>x,A=>b); q<=x nand a;end;").program
  ensure (decide (FutureSafe p.gates)) "rejected the dependency-ordered gates"
  ensure (!decide (FutureSafe p.gates.reverse)) "accepted a gate before its input driver"
  for a in [false,true] do
    for b in [false,true] do
      let values := p.eval (fun i => if i.val == 0 then a else b)
      ensure ((List.finRange p.outputs.size).all (fun i => values i == !(!b && a)))
        "named/reordered hierarchy port maps changed logic"
  let p := (← compile "
    entity t is
      port (a:in bit_vector(1 downto 0); q:out bit_vector(1 downto 0));
    end;

    architecture rtl of t is begin q(0)<=not a(1);q(1)<=a(0);end;").program
  for a in [false,true] do
    for b in [false,true] do
      let values := p.eval (fun i => if i.val == 0 then a else b)
      ensure ((List.finRange p.outputs.size).all
        (fun i => values i == (if i.val == 0 then b else !a)))
        "array ordinal routing changed VHDL index order"
  let p := (← compile "
    entity t is
      generic(N:positive:=3);
      port(q:out boolean);
    end;

    architecture rtl of t is begin q <= (N = 3);end;").program
  ensure ((List.finRange p.outputs.size).all (fun i => p.eval (fun _ => false) i))
    "generic constant expression was not specialized"
  let p := (← compile "
    entity t is
      port (a,b:in bit;sel:in boolean;q:out bit);
    end;

    architecture rtl of t is begin process(all) begin
      if sel then q<=a;else q<=b;end if;end process;end;").program
  for a in [false,true] do
    for b in [false,true] do
      for sel in [false,true] do
        let values := p.eval (fun i => if i.val == 0 then a else if i.val == 1 then b else sel)
        ensure ((List.finRange p.outputs.size).all (fun i => values i == (if sel then a else b)))
          "conditional process changed mux logic"

/-- Exercise both polarities, individual associations and nested implicit defaults. -/
private def portDefaults : IO Unit := do
  for child in ["0","1"] do
    for parent in ["0","1"] do
      let p := (← compile s!"
        entity leaf is
          port (o:out bit:='{child}');
        end;

        architecture rtl of leaf is begin end;

        entity t is
          port (q:out bit);
        end;

        architecture rtl of t is signal x:bit:='{parent}';begin
          u:entity work.leaf port map(o=>x);q<=x;end;").program
      let some i := p.named? "t.x" | throw (IO.userError "missing parent signal")
      ensure (p.nets[i].source.info.path == "t.u.o") "connected output lost its source"
      ensure (p.seeds.lookup i == some (child == "1")) "wrong output default"
  let p := (← compile "
    entity child is
      port (o:out bit_vector(1 downto 0):=\"10\");
    end;

    architecture rtl of child is begin end;

    entity t is
      port (q,r:out bit);
    end;

    architecture rtl of t is
      signal x:bit:='0';signal y:bit:='1';begin
      u:entity work.child port map(o(0)=>y,o(1)=>x);q<=x;r<=y;end;").program
  ensure ((List.finRange p.outputs.size).map (p.eval (fun _ => false)) == [true,false])
    "individual associations overwrote output defaults"
  let p := (← compile "
    entity child is
      port (o:out bit);
    end;

    architecture rtl of child is begin end;

    entity mid is
      port (o:out bit:='1');
    end;

    architecture rtl of mid is begin
      u:entity work.child port map(o);end;

    entity t is
      port (q:out bit:='1');
    end;

    architecture rtl of t is begin
      m:entity work.mid port map(q);end;").program
  ensure (p.seeds.map Prod.snd == [false]) "nested output lost its subtype default"

/-- Compare direct connections with each one-sided conversion. GHDL 6
requires both functions, so the truth tables check the direct path too. -/
private def returnPaths : IO Unit := do
  let bus := LeanVHDLTest.Synthesis.mappedBus
  let source := bus.source.source
  for (mapping, expected) in [
      ("q => line", ["0000","0101","1010","1111"]),
      ("invert(q) => line", ["1111","1010","0101","0000"]),
      ("q => flip(line)", ["0000","0110","1001","1111"])] do
    let text := source.replace "invert(q) => flip(line)" mapping
    let circuit ← compile text bus.name
    let actual ← bus.vectors.mapM fun x => IO.ofExcept (circuit.program.evalBits x)
    bus.compare mapping expected actual
    discard (must (Machine.toVerilog ⟨circuit, []⟩ true))
  let shared ← LeanVHDLTest.Synthesis.competingBus
  -- The binary API still rejects overlapping contributors. Automatic
  -- selection must use IEEE resolution, including the returning child view.
  reject (shared.source.source.replace "mapped_bus" "t") "multiple drivers"
  let file := {name := "shared.vhdl", tree := shared.source : SourceFile}
  let circuit ← IO.ofExcept (Hardware.compile [file] {entity := bus.name})
  let .resolved machine := circuit | throw (IO.userError "missing resolved converter")
  bus.compare "opposing drives" (List.replicate bus.vectors.length "XXXX")
    (← IO.ofExcept (machine.run bus.vectors))
  discard (IO.ofExcept (machine.toVerilog (hierarchical := true)))

/-- Check that extraction diagnoses unsupported state and resolution requirements. -/
private def unsupported : IO Unit := do
  reject "
    entity child is
      port (q : out bit);
    end entity;

    architecture rtl of child is
    begin
      q <= '0';
    end architecture;

    entity t is
      port (y : out bit);
    end entity;

    architecture rtl of t is
      impure function invert(b : bit) return bit is
      begin
        return not b;
      end function;
    begin
      u : entity work.child
        port map (
          invert(q) => y
        );
    end architecture;" "impure function"
  reject "
    entity t is
      port (pad : inout bit);
    end entity;

    architecture rtl of t is
    begin
      pad <= '0';
    end architecture;" "external driver model"
  reject "
    library ieee; use ieee.std_logic_1164.all;

    entity child is
      port (o:out std_logic:='0');
    end;

    architecture rtl of child is begin end;

    library ieee; use ieee.std_logic_1164.all;

    entity t is
      port (q:out std_logic);
    end;

    architecture rtl of t is begin u:entity work.child port map(q);q<='1';end;" "multiple drivers"
  reject "
    entity t is
      port (a,en:in bit;q:out bit);
    end;

    architecture rtl of t is begin
    process(a,en) begin if en='1' then q<=a;end if;end process;end;" "process must"
  reject "
    entity t is
      port (a,b:in bit;q:out bit);
    end;

    architecture rtl of t is begin
    process(a) begin q<=a and b;end process;end;" "sensitivity"
  reject "
    entity t is
      port (q:out bit);
    end;

    architecture rtl of t is begin
    q<=not q after 1 ns;end;" "cycle"
  reject "
    library ieee; use ieee.std_logic_1164.all;

    entity t is
      port (q:out std_logic);
    end;

    architecture rtl of t is begin q<='0';q<='1';end;" "multiple drivers"
  reject "
    library ieee; use ieee.std_logic_1164.all;

    entity t is
      port (q:out std_logic);
    end;

    architecture rtl of t is begin q<='X';end;" "two-state"
  reject "
    entity t is
      port (q:out bit);
    end;

    architecture rtl of t is begin
    process begin q<='1';wait for 1 ns;end process;end;" "process must"
  reject "
    entity t is
      port (q:out bit);
    end;

    architecture rtl of t is begin
    q<='0', '1' after 1 ns;end;" "unsupported process"
  reject "
    entity t is
      port (a:in bit;q:out bit);
    end;

    architecture rtl of t is
    subtype only_high is bit range '1' to '1';begin q<=only_high'(a);end;" "subtype"
  reject "
    entity t is
      port (a:in bit;q:out bit);
    end;

    architecture rtl of t is begin
    process(a) variable remembered:bit;begin q<=remembered; remembered:=a; end process;end;" "needs a clock"

/-- Read a split design through the public API and check vector order and validation. -/
private def fileEvaluation : IO Unit := do
  IO.FS.withTempFile fun entityFile entityPath => do
    entityFile.putStrLn "
      entity pair is
        port (a,b: in bit; x,y: out bit);
      end;"
    entityFile.flush
    IO.FS.withTempFile fun archFile archPath => do
      archFile.putStrLn "architecture rtl of pair is begin x <= b; y <= a; end;"
      archFile.flush
      let p := (← compilePaths [entityPath, archPath] {entity := "pair"}).program
      ensure ((← IO.ofExcept (p.evalBits "01")) == "10") "wrong output vector order"
      ensure ((← IO.ofExcept (p.evalBits "10")) == "01") "wrong input vector order"
      for invalid in ["", "0", "010", "0X"] do
        if let .ok _ := p.evalBits invalid then
          throw (IO.userError s!"accepted invalid input vector '{invalid}'")

/-- Check executable Boolean values as well as structural extraction invariants. -/
def run : IO Unit := do
  let p := (← compile "
    entity t is
      port (a,b:in bit;q:out bit);
    end;

    architecture rtl of t is signal x:bit;begin x<=a and b;q<=not x;end;").program
  ensure (p.gates.length == 2) "Boolean equations did not become two gates"
  for a in [false,true] do
    for b in [false,true] do
      let values := p.eval (fun i => if i.val == 0 then a else b)
      ensure ((List.finRange p.outputs.size).all (fun i => values i == !(a && b)))
        "generated reconvergent logic has the wrong value"
  fileEvaluation
  connections
  portDefaults
  returnPaths
  unsupported
  LeanVHDLTest.Verilog.run
  LeanVHDLTest.SchematicTests.run
  LeanVHDLTest.ResolvedTests.run
  LeanVHDLTest.Synthesis.run
  IO.println "Netlist tests passed: gate evaluation, alias routing, hierarchy, arrays, \
    generics, muxes, and explicit rejection cases."

end LeanVHDL.CircuitIR.Netlist.Tests
