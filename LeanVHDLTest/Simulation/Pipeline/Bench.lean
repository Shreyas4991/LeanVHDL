/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.Pipeline.Hazards
import LeanVHDLTest.Simulation.Composite
import LeanVHDLTest.Simulation.Pipeline.Model

/-!
# Comparing a pipelined processor with sequential execution

The generated VHDL checks control signals, retirement, and both banks
on every rising edge. Activity is sampled in the register update delta
so redundant writes remain visible. Both simulators run the same checks.
-/

namespace LeanVHDLTest.Pipeline

open Composite Examples.Pipeline

/-- Fill unused instruction fields with zero. -/
private def encode : Instruction → String
  | .nop => "(nop, 0, 0, 0, 0)"
  | .imm d value => s!"(movi, {d.val}, 0, 0, {value})"
  | .add d a b => s!"(plus, {d.val}, {a.val}, {b.val}, 0)"
  | .sub d a b => s!"(minus, {d.val}, {a.val}, {b.val}, 0)"
  | .load d addr => s!"(load, {d.val}, 0, 0, {addr.val})"
  | .store src addr => s!"(store, 0, {src.val}, 0, {addr.val})"
  | .jumpEq a b target => s!"(beq, 0, {a.val}, {b.val}, {target})"
  | .halt => "stop_word"

/-- Render a complete register or memory image in ascending address order. -/
private def bank (values : Vector UInt8 8) : String :=
  "(" ++ String.intercalate ", " (values.toArray.toList.map toString) ++ ")"

/-- Eight and 256 are outside the corresponding address spaces and denote
absence of a write or retirement, respectively. -/
private def tick (sample : Sample) : String :=
  let e := sample.effect
  let pc := (sample.retired.map UInt8.toNat).getD 256
  let reg := (e.regWrite.map (·.val)).getD 8
  let addr := (e.memWrite.map (·.val)).getD 8
  let controls := s!"{sample.stalled}, {sample.taken}, {e.state.halted}"
  s!"    tick({pc}, {reg}, {addr}, {controls}, {bank e.state.regs}, {bank e.state.ram});"

/-- Each activity attribute needs a static signal prefix. Generate one
assertion per element so a failure names the precise storage location. -/
private def transactions (name expected : String) : String :=
  String.intercalate "\n" <| (List.range 8).map fun i =>
    s!"      assert {name}({i})'active = ({expected} = {i})" ++
      s!" report \"{name}({i}) write expected \" & boolean'image({expected} = {i}) severity failure;"

/-- Provide a bounded ROM and reset the architectural state between runs. -/
private def harness (code : Array Instruction) : String :=
  let rom := String.intercalate ",\n    " (code.toList.map encode)
  s!"use work.cpu_types.all;

entity bench is
end entity;

architecture sim of bench is
  constant code : program(0 to {code.size - 1}) := (
    {rom});
  signal clk, reset : bit;
  signal fetched : instruction;
  signal pc : byte_value;
  signal stalled, taken, halted : boolean;
  signal retired : stage;
  signal regs, ram : bank;
begin
  fetched <= code(pc) when pc <= code'high else stop_word;
  cpu : entity work.pipeline
    port map (clk, reset, fetched, pc, stalled, taken, halted, retired, regs, ram);

  process
    procedure restart is
    begin
      reset <= '1';
      clk <= '0';
      wait for 1 ns;
      clk <= '1';
      wait for 1 ns;
      assert pc = 0 and not retired.valid and not stalled and not taken and not halted
        report \"reset left an instruction active\" severity failure;
      assert regs = (regs'range => 0) and ram = (ram'range => 0)
        report \"reset failed to clear storage\" severity failure;
      reset <= '0';
    end procedure;"

/-- Check the write delta, then allow combinational forwarding to settle. -/
private def observer : String :=
  s!"
    procedure tick(expected_pc, dest, addr : natural;
                   hold, redirect, stopped : boolean; r, m : bank) is
    begin
      clk <= '0';
      wait for 1 ns;
      clk <= '1';
      wait until rising_edge(clk);
      wait for 0 ns;
{transactions "regs" "dest"}
{transactions "ram" "addr"}
      wait for 1 ns;
      assert stalled = hold report \"incorrect load stall\" severity failure;
      assert taken = redirect report \"incorrect branch decision\" severity failure;
      assert halted = stopped report \"incorrect halt cycle\" severity failure;
      assert retired.valid = (expected_pc /= 256) report \"incorrect retirement cycle\" severity failure;
      if expected_pc /= 256 then
        assert retired.pc = expected_pc and retired.inst = code(expected_pc)
          report \"retired the wrong instruction\" severity failure;
      end if;
      assert regs = r report \"register state mismatch\" severity failure;
      assert ram = m report \"memory state mismatch\" severity failure;
    end procedure;
  begin
    restart;"

/-- Optionally replay a prefix and reset while an instruction is in flight.
A fixed instruction count prevents a shortened program from passing. -/
def replay (label : String) (code : Array Instruction) (retirements stalls branches : Nat)
    (resetAfter := 0) : IO Case := do
  let samples ← IO.ofExcept (predict code)
  unless (samples.filter (·.retired.isSome)).size == retirements &&
      (samples.filter (·.stalled)).size == stalls && (samples.filter (·.taken)).size == branches do
    throw (IO.userError s!"{label}: unexpected execution path")
  let steps := samples.toList.map tick
  let start := if resetAfter == 0 then [] else steps.take resetAfter ++ ["    restart;"]
  let body := String.intercalate "\n" (start ++ steps)
  let source := design.source ++ "\n\n" ++ harness code ++ observer ++ "\n" ++ body ++ "
    report \"completed\";
    wait;
  end process;
end architecture;"
  return {label, source, expected := .complete}

end LeanVHDLTest.Pipeline
