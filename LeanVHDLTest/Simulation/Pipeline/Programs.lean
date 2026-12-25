/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Simulation.Pipeline.Bench

/-!
# Instruction sequences that expose pipeline hazards

The short programs isolate forwarding priority, load dependencies,
branch redirection and reset. The loop revisits the same PC with
different data. The wraparound program executes the final ROM entry.
-/

namespace LeanVHDLTest.Pipeline

open Composite Examples.Pipeline

/-- Two writes to the same register compete for forwarding. Subsequent
operations read both bypass paths and cross both arithmetic boundaries. -/
private def forwarding : Array Instruction := #[
  .imm 1 11, .imm 1 23, .sub 2 1 0, .add 3 2 1, .sub 4 2 3,
  .imm 5 255, .imm 6 1, .add 7 6 5, .nop, .add 1 5 3, .halt]

/-- Load into a store, an ALU right input and an ALU left input. Include
a read at a different address from a simultaneous write. -/
private def memory : Array Instruction := #[
  .imm 1 165, .store 1 2, .load 2 2, .store 2 4, .load 3 4, .add 4 1 3,
  .store 4 2, .load 5 4, .sub 6 5 4, .store 6 2, .load 7 2, .halt]

/-- Loads into register zero or followed by an overwrite require no stall.
The repeated writes of nine still have to generate transactions. -/
private def independent : Array Instruction := #[
  .imm 0 42, .imm 1 9, .store 1 0, .load 0 0, .add 2 0 0, .load 3 0,
  .imm 3 7, .add 4 0 3, .store 1 0, .imm 1 9, .nop, .halt]

/-- Sum five through one. Forward the loop counter to a conditional
branch and the final memory read to a second conditional branch. -/
private def sumLoop : Array Instruction := #[
  .imm 1 5, .imm 2 1, .add 3 3 1, .sub 1 1 2, .jumpEq 1 0 7,
  .jumpEq 0 0 2, .store 0 1, .store 3 1, .load 4 1, .jumpEq 4 3 12,
  .store 0 1, .halt, .halt, .store 0 1, .imm 4 77]

/-- Branch on a load result that differs from the comparison register.
The fall-through store must commit, and the operations after halt must not. -/
private def fallThrough : Array Instruction := #[
  .imm 1 7, .imm 2 9, .store 1 3, .load 3 3, .jumpEq 3 2 7,
  .store 2 4, .halt, .store 1 4, .imm 3 42]

/-- An initial jump to 255 wraps back to zero. On the second visit the
condition has changed, so the processor retires the halt at address one. -/
private def wraparound : Array Instruction :=
  #[.jumpEq 0 1 255, .halt] ++ Array.replicate 253 .nop ++ #[.imm 1 1]

/-- Rotate direct and forwarded operands through every register and RAM
address. Two of the sixteen dependent loads target the constant zero
register and must neither stall nor write it. -/
private def sweep : Array Instruction := Id.run do
  let mut code : Array Instruction := #[]
  for i in List.finRange 8 do
    let j := i + 1
    let value := (17 + 29 * i.val).toUInt8
    code := code ++ #[.imm i value, .store i i, .load j i, .add 5 i j,
      .load i j, .sub 7 i 5, .store 7 i, .load 6 i]
  return code.push .halt

/-- Test the interactive waveform and programs checked by sequential execution.
The reset interrupts the first store immediately before it would commit. -/
def cases : IO (List Case) := do
  let exampleCase : Case :=
    {label := "branchWaveform", source := design.source ++ "\n\n" ++ demo.source, expected := .complete}
  return [exampleCase,
    ← replay "forwarding" forwarding 11 0 0,
    ← replay "loadUse" memory 12 3 0,
    ← replay "independent" independent 12 0 0,
    ← replay "sumLoop" sumLoop 25 1 6,
    ← replay "fallThrough" fallThrough 7 1 0,
    ← replay "wraparound" wraparound 4 0 1,
    ← replay "sweep" sweep 65 14 0,
    ← replay "resetStore" memory 12 3 0 5]

end LeanVHDLTest.Pipeline
