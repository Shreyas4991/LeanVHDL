/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

/-!
# Sequential reference semantics for the pipeline example

The interpreter completes one instruction at a time. It records both
the resulting state and the destination of each write, even if the
value did not change. A separate pass assigns retirement cycles to the
executed path using the costs of load dependencies and taken branches.
-/

namespace LeanVHDLTest.Pipeline

/-- An instruction in the example's eight-bit instruction set. -/
inductive Instruction where
  /-- Retire without modifying data. -/
  | nop
  /-- Load a byte literal into a register. -/
  | imm (dst : Fin 8) (value : UInt8)
  /-- Add modulo 256. -/
  | add (dst a b : Fin 8)
  /-- Subtract modulo 256. -/
  | sub (dst a b : Fin 8)
  /-- Read a byte at a fixed address. -/
  | load (dst address : Fin 8)
  /-- Write a register to a fixed address. -/
  | store (src address : Fin 8)
  /-- Jump to an absolute instruction index if the registers agree. -/
  | jumpEq (a b : Fin 8) (target : UInt8)
  /-- Terminate execution after committing older instructions. -/
  | halt

/-- The state visible between instructions. -/
structure State where
  /-- Address of the next instruction, wrapping at 256. -/
  pc : UInt8 := 0
  /-- Architectural registers. Register zero is immutable. -/
  regs : Vector UInt8 8 := Vector.replicate 8 0
  /-- Byte-addressed data memory. -/
  ram : Vector UInt8 8 := Vector.replicate 8 0
  /-- True after a halt retires. -/
  halted : Bool := false

/-- Effects of one instruction, including writes that leave the same value. -/
structure Effect where
  /-- Architectural state after retirement. -/
  state : State
  /-- Target of the register transaction, if any. -/
  regWrite : Option (Fin 8) := none
  /-- Target of the memory transaction, if any. -/
  memWrite : Option (Fin 8) := none
  /-- Whether this instruction redirected control flow. -/
  taken : Bool := false

/-- Discard attempts to write register zero, including the write transaction. -/
private def writeReg (s : State) (dst : Fin 8) (value : UInt8) : Effect :=
  if dst == 0 then {state := s}
  else {state := {s with regs := s.regs.set dst value}, regWrite := some dst}

/-- Execute directly against the previous architectural state. -/
private def execute (s : State) (op : Instruction) : Effect :=
  let next := {s with pc := s.pc + 1}
  match op with
  | .nop => {state := next}
  | .imm d value => writeReg next d value
  | .add d a b => writeReg next d (s.regs[a] + s.regs[b])
  | .sub d a b => writeReg next d (s.regs[a] - s.regs[b])
  | .load d addr => writeReg next d s.ram[addr]
  | .store src addr => {state := {next with ram := s.ram.set addr s.regs[src]}, memWrite := some addr}
  | .jumpEq a b target =>
    if s.regs[a] == s.regs[b] then {state := {s with pc := target}, taken := true}
    else {state := next}
  | .halt => {state := {next with halted := true}}

/-- A completed instruction and its original address. -/
private structure Retirement where
  /-- Program counter before execution. -/
  pc : UInt8
  /-- Decoded operation at that address. -/
  op : Instruction
  /-- Changes visible at retirement. -/
  effect : Effect

/-- Reject accidental fall-through and nonterminating test programs. -/
private def interpret (code : Array Instruction) : Except String (Array Retirement) := do
  unless code.size ≤ 256 do throw "program exceeds the instruction address space"
  let mut state : State := {}
  let mut path := #[]
  for _ in [:256] do
    let some op := code[state.pc.toNat]? | throw s!"no instruction at PC {state.pc}"
    let effect := execute state op
    path := path.push (Retirement.mk state.pc op effect)
    if effect.state.halted then return path
    state := effect.state
  throw "test program did not halt within 256 instructions"

/-- A load costs an extra cycle only when the next instruction reads its result. -/
private def loadDelay (item : Retirement) (next : Option Retirement) : Bool := Id.run do
  let .load dst _ := item.op | return false
  if dst == 0 then return false
  let some consumer := next | return false
  match consumer.op with
  | .add _ a b | .sub _ a b | .jumpEq a b _ => return dst == a || dst == b
  | .store src _ => return dst == src
  | _ => return false

/-- Expected outputs immediately after one rising edge. -/
structure Sample where
  /-- Retiring address. A bubble has no address. -/
  retired : Option UInt8 := none
  /-- State and write transactions at this edge. -/
  effect : Effect
  /-- Decode must hold the dependent instruction for one cycle. -/
  stalled : Bool := false
  /-- Execute has resolved a taken branch. -/
  taken : Bool := false

/-- The first instruction enters execute after edge two and retires on edge
five. Stall and redirect are combinational outputs of execute. A taken
branch discards two younger instructions.
Observe five more edges after halt to catch a pipeline that keeps running. -/
def predict (code : Array Instruction) : Except String (Array Sample) := do
  let path ← interpret code
  let mut samples : Array Sample := Array.replicate 4 {effect := {state := {}}}
  for item in path, i in [:path.size] do
    let stalled := loadDelay item path[i + 1]?
    let taken := item.effect.taken
    samples := samples.modify (samples.size - 3) fun s => {s with stalled, taken}
    samples := samples.push {retired := some item.pc, effect := item.effect}
    let gap := if item.effect.state.halted then 5 else if taken then 2 else if stalled then 1 else 0
    for _ in [:gap] do
      samples := samples.push {effect := {state := item.effect.state}}
  return samples

end LeanVHDLTest.Pipeline
