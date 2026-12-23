/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL.CircuitIR.Netlist.Model

/-!
# Constant folding for circuit equations

The optimizer specializes a gate with one constant input from its truth
table. It also removes constant muxes and double inversions. Each rewrite
preserves the result on partial pin assignments, including an unknown
power-up state. This rules out two-state identities such as X xor X = 0.
-/

namespace LeanVHDL.CircuitIR.Netlist.Formula

/-- A missing bit is an unknown value, including an undefined quotient. -/
abbrev Bit := Option Bool

/-- A controlling input can determine a result before the other input is known. -/
private def binaryValue (op : Binary) (a b : Bit) : Bit := do
  if let some x := a then
    if op.apply x false == op.apply x true then return op.apply x false
  if let some y := b then
    if op.apply false y == op.apply true y then return op.apply false y
  return op.apply (← a) (← b)

/-- Evaluate a scalar equation on a possibly incomplete state. -/
def sample (pins : Array Bit) : Formula n → Bit
  | .read i _ => pins[i.val]?.join
  | .constant x => some x
  | .word spec i m args => do
    spec.bit i (← (List.finRange m).mapM fun j => sample pins (args j))
  | .not a => (sample pins a).map (!·)
  | .binary op a b => binaryValue op (sample pins a) (sample pins b)
  | .choose c x y =>
    match sample pins c with
    | some true => sample pins x
    | some false => sample pins y
    | none =>
      let a := sample pins x
      if a == sample pins y then a else none

/-- The four Boolean functions of one variable, indexed by their truth table. -/
private def unary (lo hi : Bool) (x : Formula n) : Formula n :=
  if lo == hi then .constant lo else if lo then .not x else x

/-- Specialize on a literal at either input, also handling two literals. -/
private def foldGate (op : Binary) (a b : Formula n) : Formula n :=
  match a, b with
  | .constant x, .constant y => .constant (op.apply x y)
  | .constant x, y => unary (op.apply x false) (op.apply x true) y
  | x, .constant y => unary (op.apply false y) (op.apply true y) x
  | x, y => .binary op x y

/-- Fold the children before simplifying each parent gate. -/
def simplify : Formula n → Formula n
  | .not a => match simplify a with
    | .constant b => .constant (!b)
    | .not x => x
    | x => .not x
  | .binary op a b => foldGate op (simplify a) (simplify b)
  | .choose c x y => match simplify c with
    | .constant b => if b then simplify x else simplify y
    | c' => .choose c' (simplify x) (simplify y)
  | x => x

/-- All gate truth tables agree with left specialization, even at X. -/
private theorem left (pins : Array Bit) (op : Binary) (b : Bool) (x : Formula n) :
    sample pins (unary (op.apply b false) (op.apply b true) x) =
      binaryValue op (some b) (sample pins x) := by
  cases h : sample pins x with
  | none => cases op <;> cases b <;> simp [unary, sample, Binary.apply, h] <;> rfl
  | some v => cases v <;> cases op <;> cases b <;> simp [unary, sample, Binary.apply, h] <;> rfl

/-- Right specialization has the same guarantee. -/
private theorem right (pins : Array Bit) (op : Binary) (b : Bool) (x : Formula n) :
    sample pins (unary (op.apply false b) (op.apply true b) x) =
      binaryValue op (sample pins x) (some b) := by
  cases h : sample pins x with
  | none => cases op <;> cases b <;> simp [unary, sample, Binary.apply, h] <;> rfl
  | some v => cases v <;> cases op <;> cases b <;> simp [unary, sample, Binary.apply, h] <;> rfl

/-- Folding a single gate preserves its value. -/
private theorem foldGate_eq (pins : Array Bit) (op : Binary) (x y : Formula n) :
    sample pins (foldGate op x y) = binaryValue op (sample pins x) (sample pins y) := by
  unfold foldGate
  split
  · rename_i a b
    cases a <;> cases b <;> cases op <;> rfl
  · exact left pins op _ _
  · exact right pins op _ _
  · rfl

/-- The simplifier preserves every scalar result for every pin assignment. -/
theorem sample_simplify (pins : Array Bit) (e : Formula n) :
    sample pins e.simplify = sample pins e := by
  induction e with
  | constant | read | word => rfl
  | binary op a b ha hb => simp only [simplify, foldGate_eq, sample, ha, hb]
  | not a ha =>
    rw [simplify, sample, ← ha]
    cases a.simplify <;> try rfl
    rename_i x
    simp only [sample]
    cases sample pins x <;> simp
  | choose c a b hc ha hb =>
    rw [simplify, sample, ← hc, ← ha, ← hb]
    cases c.simplify <;> try rfl
    rename_i v
    cases v <;> rfl

end LeanVHDL.CircuitIR.Netlist.Formula
