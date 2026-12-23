/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL.CircuitIR.Netlist.Model

/-!
# Logic and arithmetic simplification for circuit equations

The optimizer specializes a gate with one constant input from its truth
table. It simplifies redundant inputs, muxes, nested word operands and
constant arithmetic, including signed division and remainder. Each rewrite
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

/-- Reordering either input of a binary primitive preserves controlling
values and unknowns. This justifies sorting the inputs for gate sharing. -/
theorem sample_binary_comm (pins : Array Bit) (op : Binary) (a b : Formula n) :
    sample pins (.binary op a b) = sample pins (.binary op b a) := by
  have comm : ∀ x y, binaryValue op x y = binaryValue op y x := by
    rintro (_ | (_ | _)) (_ | (_ | _)) <;> cases op <;> rfl
  exact comm _ _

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

/-- The diagonal of AND or OR is identity even at X. A comparison,
XOR or XNOR of an unknown with itself must stay unknown. -/
private def diagonal (op : Binary) (a b : Formula n) : Formula n :=
  match a, b with
  | .read i _, .read j _ =>
    if i == j then
      match op with
      | .and | .or => a
      | .nand | .nor => .not a
      | _ => foldGate op a b
    else foldGate op a b
  | _, _ => foldGate op a b

/-- Simplify muxes even when the select pin can be unknown. -/
private def mux (c x y : Formula n) : Formula n :=
  match c with
  | .constant b => if b then x else y
  | _ => match x, y with
    | .read i _, .read j _ => if i == j then x else .choose c x y
    | .constant a, .constant b => if a == b then x else if a then c else .not c
    | _, _ => .choose c x y

/-- Literal operands are sufficient to evaluate one word bit. A zero
divisor or missing lookup row leaves the original expression intact. -/
private def literal : Formula n → Bit
  | .constant b => some b
  | _ => none

/-- Reuse the same signed and fixed-width semantics as the evaluator. -/
private def foldWord (spec : WordSpec) (i m : Nat) (args : Fin m → Formula n) : Formula n :=
  let inputs := (List.finRange m).mapM fun j => literal (args j)
  match inputs.bind (spec.bit i) with
  | some bit => .constant bit
  | none => .word spec i m args

/-- Fold the children before simplifying each parent gate. -/
def simplify : Formula n → Formula n
  | .not a => match simplify a with
    | .constant b => .constant (!b)
    | .not x => x
    | x => .not x
  | .binary op a b => diagonal op (simplify a) (simplify b)
  | .word spec i m args => foldWord spec i m fun j => simplify (args j)
  | .choose c x y => match simplify c with
    | .constant b => if b then simplify x else simplify y
    | c' => mux c' (simplify x) (simplify y)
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

/-- Repeated net references have identical values regardless of port aliases. -/
private theorem diagonal_eq (pins : Array Bit) (op : Binary) (x y : Formula n) :
    sample pins (diagonal op x y) = binaryValue op (sample pins x) (sample pins y) := by
  unfold diagonal
  split
  · rename_i i a j b
    by_cases h : i = j
    · subst j
      cases op <;> simp only [beq_self_eq_true, ite_true, foldGate_eq, sample] <;>
        cases e : pins[i.val]?.join with
        | none => rfl
        | some v => cases v <;> rfl
    · simp [h, foldGate_eq]
  · exact foldGate_eq pins op x y

/-- Mux simplification preserves agreement of both data inputs at X. -/
private theorem mux_eq (pins : Array Bit) (c x y : Formula n) :
    sample pins (mux c x y) = sample pins (.choose c x y) := by
  unfold mux
  split
  · rename_i b
    cases b <;> rfl
  · split
    · rename_i i a j b
      split
      · rename_i h
        have eq := eq_of_beq h
        subst j
        simp only [sample]
        cases sample pins c <;> simp
        rename_i v
        cases v <;> rfl
      · rfl
    · rename_i a b
      cases a <;> cases b <;> simp [sample] <;> cases sample pins c with
        | none => rfl
        | some v => cases v <;> rfl
    · rfl

/-- Whenever every operand has become a literal, sampling returns exactly
those bits, independently of the current values of the pins. -/
private theorem literals_eq (pins : Array Bit) (args : Fin m → Formula n)
    (indices : List (Fin m)) (bits : List Bool)
    (h : indices.mapM (fun j => literal (args j)) = some bits) :
    indices.mapM (fun j => sample pins (args j)) = some bits := by
  induction indices generalizing bits with
  | nil => exact h
  | cons j js ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b,hb,rest,hr,he⟩ := h
    have eq : sample pins (args j) = some b := by
      cases e : args j <;> simp [e, literal] at hb
      simp [sample, hb]
    rw [List.mapM_cons, eq]
    simp [ih rest hr]
    exact Option.some.inj he

/-- Word folding replaces only defined results. -/
private theorem foldWord_eq (pins : Array Bit) (spec : WordSpec) (i m : Nat)
    (args : Fin m → Formula n) :
    sample pins (foldWord spec i m args) = sample pins (.word spec i m args) := by
  unfold foldWord
  dsimp only
  split
  · rename_i bit h
    obtain ⟨inputs,hi,hb⟩ := Option.bind_eq_some_iff.mp h
    simp only [sample, literals_eq pins args _ _ hi]
    exact hb.symm
  · rfl

/-- The simplifier preserves every scalar result for every pin assignment. -/
theorem sample_simplify (pins : Array Bit) (e : Formula n) :
    sample pins e.simplify = sample pins e := by
  induction e with
  | constant | read => rfl
  | word spec i m args ih => simp only [simplify, foldWord_eq, sample, ih]
  | binary op a b ha hb => simp only [simplify, diagonal_eq, sample, ha, hb]
  | not a ha =>
    rw [simplify, sample, ← ha]
    cases a.simplify <;> try rfl
    rename_i x
    simp only [sample]
    cases sample pins x <;> simp
  | choose c a b hc ha hb =>
    rw [simplify, sample, ← hc, ← ha, ← hb]
    cases c.simplify <;> simp only [mux_eq, sample]
    rename_i v
    cases v <;> rfl

end LeanVHDL.CircuitIR.Netlist.Formula
