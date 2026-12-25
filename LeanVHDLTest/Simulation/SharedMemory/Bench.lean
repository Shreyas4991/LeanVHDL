/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.SharedMemory.Contention
import LeanVHDLTest.Simulation.Composite
import LeanVHDLTest.Simulation.SharedMemory.Model

/-!
# Cycle-by-cycle checks of the shared memory system

Each master supplies an ordered list of operations. The Lean model turns
the lists into VHDL stimuli and expected results, shared by both simulators.
The bus gets a full nanosecond to settle on either side of the active edge.
-/

namespace LeanVHDLTest.SharedMemory

open Composite Examples.SharedMemory

/-- Format an unsigned value as a fixed-width hexadecimal VHDL literal. -/
private def hex (width value : Nat) : String :=
  let digits := Nat.toDigits 16 value
  "x\"" ++ String.ofList (List.replicate (width - digits.length) '0' ++ digits) ++ "\""

/-- Preserve the difference between no request, a read and a zero-mask write. -/
private def drive : Option Command → String
  | none => "inactive"
  | some cmd =>
    let mask := hex 1 (cmd.mask.map (·.val) |>.getD 0)
    s!"(true, {cmd.address.val}, {cmd.mask.isSome}, {mask}, {hex 8 cmd.data.toNat})"

/-- Spell a grant or an acknowledgement in the VHDL enumeration. -/
private def ownerName : Option Master → String
  | none => "idle"
  | some .a => "master_a"
  | some .b => "master_b"

/-- Drive one pair of requests and compare every registered output. -/
private def tick (sample : Sample) : String :=
  let rst := if sample.reset then "'1'" else "'0'"
  let inputs := s!"{rst}, {sample.stall}, {drive sample.a}, {drive sample.b}"
  let outputs := s!"{ownerName sample.owner}, {ownerName sample.response}"
  s!"    tick({inputs}, {outputs}, {hex 8 sample.first.toNat}, {hex 8 sample.second.toNat});"

/-- A single process controls the clock and observes outputs after delta settling. -/
private def harness : String :=
  "use work.bus_types.all;

entity bench is
end entity;

architecture sim of bench is
  signal clk, reset : bit;
  signal a, b : request := inactive;
  signal stall, ack_a, ack_b : boolean;
  signal owner : owner_kind;
  signal q_a, q_b : word;
begin
  dut : entity work.shared_memory
    port map (clk, reset, stall, a, b, owner, ack_a, ack_b, q_a, q_b);

  process
    procedure tick(rst : bit; pause : boolean; left, right : request;
                   grant, response : owner_kind; first, second : word) is
    begin
      clk <= '0';
      reset <= rst;
      stall <= pause;
      a <= left;
      b <= right;
      wait for 1 ns;
      clk <= '1';
      wait for 1 ns;
      assert owner = grant report \"incorrect owner\" severity failure;
      assert ack_a = (response = master_a) and ack_b = (response = master_b)
        report \"wrong acknowledgement\" severity failure;
      assert q_a = first report \"incorrect A readback\" severity failure;
      assert q_b = second report \"incorrect B readback\" severity failure;
    end procedure;
  begin"

/-- Reject a shortened schedule before either simulator can count it as a pass. -/
private def replay (label : String) (traffic : Traffic) (edges doneA doneB : Nat) : IO Case := do
  let samples ← IO.ofExcept (predict traffic)
  let count := fun m => (samples.filter (·.response == some m)).size
  unless samples.size == edges && count .a == doneA && count .b == doneB do
    throw (IO.userError s!"{label}: unexpected schedule length or response counts")
  let body := String.intercalate "\n" (samples.toList.map tick)
  let source := design.source ++ "\n\n" ++ harness ++ "\n" ++ body ++ "
    report \"completed\";
    wait;
  end process;
end architecture;"
  return {label, source, expected := .complete}

/-- A read starts no earlier than the indicated rising edge. -/
private def readWord (address : Fin 8) (earliest := 1) : Command :=
  {address, earliest}

/-- A write holds its data, mask and address throughout backpressure. -/
private def writeWord (address : Fin 8) (mask : Fin 16) (data : UInt32) (earliest := 1) : Command :=
  {address, mask := some mask, data, earliest}

/-- Initialize each word before applying a mask with four distinct replacement bytes. -/
private def masks : Traffic :=
  let commands := (List.finRange 16).flatMap fun mask =>
    let addr : Fin 8 := ⟨mask.val % 8, Nat.mod_lt _ (by decide)⟩
    [writeWord addr 15 0x11223344, writeWord addr mask 0xaabbccdd, readWord addr]
  {a := commands, b := []}

/-- Both queues stay nonempty for sixteen grants each. Read all eight words
in opposite orders so swapped responses cannot pass by returning equal data. -/
private def contention : Traffic :=
  let words := List.finRange 8
  let first := words.map fun i => writeWord i 15 (0x12345670 + i.val.toUInt32)
  let second := words.map fun i => writeWord i 5 (0x89abcdef - i.val.toUInt32)
  {a := first ++ words.map (readWord ·), b := second ++ words.reverse.map (readWord ·),
   pauses := [3, 4, 5, 11, 12, 14, 31, 32, 33, 34, 57, 78, 89]}

/-- A arrives during B's stalled request. Later the bus is idle before
both masters request it again, preserving the previous winner's priority rule. -/
private def arrivals : Traffic :=
  {a := [readWord 7 3, writeWord 7 10 0x55667788, readWord 7 32],
   b := [writeWord 7 15 0x01020304, readWord 7 32],
   pauses := [2, 3, 4, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19]}

/-- Cancel a write on its scheduled completion and another during a stall.
Read back both addresses and the value committed before reset. -/
private def cancellations : Traffic :=
  {a := [writeWord 0 15 0x12345678, writeWord 0 15 0xffffffff, readWord 3 11, readWord 0],
   b := [readWord 0, readWord 0, writeWord 3 15 0xdeadbeef],
   pauses := [11, 12], resets := [6, 12]}

/-- Include the interactive example as well as the generated traffic. -/
def cases : IO (List Case) := do
  let exampleCase : Case :=
    {label := "partialWrite", source := design.source ++ "\n\n" ++ demo.source, expected := .complete}
  return [exampleCase,
    ← replay "byteMasks" masks 170 48 0,
    ← replay "contention" contention 125 16 16,
    ← replay "lateArrival" arrivals 43 3 2,
    ← replay "resetDuringWrite" cancellations 21 3 2]

end LeanVHDLTest.SharedMemory
