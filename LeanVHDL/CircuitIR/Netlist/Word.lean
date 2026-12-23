/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL.CircuitIR.Source

/-!
# Multiplication and division in a scalar circuit

A word operation has one result bit per equation. Each equation refers to
the same input layout, allowing the exporter to emit one shared arithmetic
operation. A literal position consumes no net. Dynamic positions consume
nets in left-to-right order, first the left operand, then the right.
-/

namespace LeanVHDL.CircuitIR.Netlist

/-- A word-level operation with a shared operand layout across output bits. -/
inductive WordOp where
  /-- Full-width product. -/
  | product
  /-- Quotient truncated toward zero. -/
  | quotient
  /-- Remainder with the dividend's sign. -/
  | remainder
  /-- Modulus with the divisor's sign. -/
  | modulus
  /-- Read the first enabled constant row. The last row is the fallback. -/
  | lookup (rows : List (List Bool))
  deriving BEq, Repr, Inhabited

/-- A packed operand layout. A missing literal denotes a wire input. -/
structure WordSpec where
  /-- Operator selected by overload resolution. -/
  op : WordOp
  /-- Interpret the high bit of each operand as a two's-complement sign. -/
  signed : Bool
  /-- Most significant bit first. -/
  left : List (Option Bool)
  /-- Most significant bit first. -/
  right : List (Option Bool)
  deriving BEq, Repr, Inhabited

namespace WordSpec

/-- Output width before any enclosing type conversion or slice. -/
def width (spec : WordSpec) : Nat :=
  match spec.op with
  | .product => spec.left.length + spec.right.length
  | .lookup rows => (rows.headD []).length
  | .quotient => spec.left.length
  | .remainder | .modulus => spec.right.length

/-- Expand literal positions and partition the ordered input wires. -/
def operands (spec : WordSpec) (literal : Bool → α) (inputs : List α) : List α × List α := Id.run do
  let mut rest := inputs
  let mut bits := []
  for bit in spec.left ++ spec.right do
    match bit, rest with
    | some b, _ => bits := literal b :: bits
    | none, x :: xs => bits := x :: bits; rest := xs
    | none, [] => return ([], [])
  bits := bits.reverse
  return (bits.take spec.left.length, bits.drop spec.left.length)

/-- Read an arbitrary-width two's-complement or unsigned value. -/
def decode (signed : Bool) (bits : List Bool) : Int :=
  let raw := bits.foldl (fun (n : Int) bit => 2 * n + if bit then 1 else 0) 0
  if signed && bits.headD false then raw - 2 ^ bits.length else raw

/-- Select one bit of the wrapped result. Division by zero has no binary value. -/
def bit (spec : WordSpec) (index : Nat) (inputs : List Bool) : Option Bool := do
  let (a,b) := spec.operands id inputs
  let x := decode spec.signed a
  let y := decode spec.signed b
  let select := fun (value : Int) => some ((value % (2 ^ spec.width : Int)).toNat.testBit index)
  match spec.op with
  | .lookup rows => do
    let row ← rows[a.idxOf true]?
    row[spec.width - 1 - index]?
  | .product => select (x * y)
  | .quotient => if y == 0 then none else select (x.tdiv y)
  | .remainder => if y == 0 then none else select (x.tmod y)
  | .modulus =>
    guard (y != 0)
    let r := x.tmod y
    select (if r == 0 || (r < 0) == (y < 0) then r else r + y)

end WordSpec
end LeanVHDL.CircuitIR.Netlist
