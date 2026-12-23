/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Catalog

/-!
# Boolean equations for vector operations

Vectors are lists of scalar equations in VHDL left-to-right order. Numeric
operations treat the first element as the most significant bit. Only carry
propagation visits the list in reverse. Each result bit can drive a gate,
a register or a latch through the same expression interface.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore

/-- Scalarize a one-bit operand, rejecting accidental vector truncation. -/
def single (bits : List (Formula n)) (origin : Origin) : Result (Formula n) :=
  match bits with
  | [bit] => pure bit
  | _ => fail "expected one scalar bit" origin

/-- Test vectors for exact equality. Different lengths cannot match. -/
def equalBits (xs ys : List (Formula n)) : Formula n :=
  if xs.length != ys.length then .constant false
  else match xs.zipWith (Formula.binary .eq) ys with
    | [] => .constant true
    | a :: rest => rest.foldl (.binary .and · ·) a

/-- Equality against one literal of a valid one-hot value needs only
the selected lane. The state encoder guarantees one asserted lane. -/
def stateEqual (oneHot : Bool) (xs ys : List (Formula n)) : Formula n := Id.run do
  if oneHot && xs.length == ys.length && ys.all (fun e => e matches .constant _) then
    if let some (_,i) := ys.zipIdx.find? (fun (v,_) => v == .constant true) then
      if let some bit := xs[i]? then return bit
  return equalBits xs ys

/-- Extend from the sign or with zero. Narrowing a signed RESIZE retains
the original sign bit, unlike an arithmetic operation that wraps. -/
def resizeBits (signed : Bool) (width : Nat) (xs : List (Formula n)) : List (Formula n) :=
  let sign := if signed then xs.headD (.constant false) else .constant false
  if width ≥ xs.length then List.replicate (width - xs.length) sign ++ xs
  else if signed && width > 0 then sign :: xs.drop (xs.length - width + 1)
  else xs.drop (xs.length - width)

/-- Encode a static scalar operand using the other operand's width. -/
def integerBits (value : Int) (width : Nat) : List (Formula n) :=
  let raw := (value % (2 ^ width : Int)).toNat
  (List.range width).reverse.map fun i => .constant (raw.testBit i)

/-- Full adder with a carry mux. Complementing the second operand and
supplying carry-in one gives subtraction modulo two to the result width. -/
private def addBits (sub : Bool) (xs ys : List (Formula n)) : List (Formula n) := Id.run do
  let mut carry := Formula.constant (n := n) sub
  let mut result := []
  for x in xs.reverse, y in ys.reverse do
    let y := if sub then .not y else y
    let p := Formula.binary .xor x y
    result := .binary .xor p carry :: result
    carry := .choose p carry x
  return result

/-- On a signed comparison, reversing the sign-bit ordering puts all
negative values before the nonnegative values. -/
private def lessBits (signed : Bool) (xs ys : List (Formula n)) : Formula n := Id.run do
  let mut lt := Formula.constant (n := n) false
  for (x,y) in (xs.zip ys).reverse, i in [:xs.length] do
    let smaller := if signed && i + 1 == xs.length then x else .not x
    lt := .choose (.binary .xor x y) smaller lt
  return lt

/-- Select equally sized vectors one bit at a time. -/
def chooseBits (test : Formula n) (xs ys : List (Formula n)) : List (Formula n) :=
  xs.zipWith (Formula.choose test) ys

/-- Literal positions stay in the word layout. Other positions carry their
full input equation, including nested arithmetic and conditional data. -/
private def wordBits (op : WordOp) (signed : Bool) (xs ys : List (Formula n))
    (origin : Origin) : Result (List (Formula n)) := do
  let mut inputs := #[]
  let mut layout := []
  for bit in xs ++ ys do
    match bit with
    | .constant b => layout := some b :: layout
    | _ =>
      inputs := inputs.push bit
      layout := none :: layout
  let spec : WordSpec := {
    op, signed, left := layout.reverse.take xs.length, right := layout.reverse.drop xs.length }
  if op != .product && spec.right.all (· == some false) then fail "division by zero" origin
  return (List.range spec.width).reverse.map fun i => .word spec i inputs.size (fun j => inputs[j])

/-- Arithmetic, comparison and bitwise operands arrive in ordinal order.
Use exact widths for logical operations and extend numeric operands only. -/
def binaryBits (op : String) (numeric signed : Bool) (xs ys : List (Formula n))
    (origin : Origin) : Result (List (Formula n)) := do
  if op == "&" then return xs ++ ys
  if let some gate := binary? op then
    unless gate == .eq || gate == .ne do
      if xs.length != ys.length then fail "bitwise operand length mismatch" origin
      return xs.zipWith (Formula.binary gate) ys
  if numeric && (xs.isEmpty || ys.isEmpty) then fail "null numeric operand" origin
  if numeric then
    match op with
    | "*" => return ← wordBits .product signed xs ys origin
    | "/" => return ← wordBits .quotient signed xs ys origin
    | "rem" => return ← wordBits .remainder signed xs ys origin
    | "mod" => return ← wordBits .modulus signed xs ys origin
    | _ => pure ()
  let width := max xs.length ys.length
  let a := if numeric then resizeBits signed width xs else xs
  let b := if numeric then resizeBits signed width ys else ys
  match op with
  | "=" => return [equalBits a b]
  | "/=" =>
    if let ([x], [y]) := (a, b) then return [.binary .ne x y]
    return [.not (equalBits a b)]
  | "+" | "-" =>
    unless numeric do fail "arithmetic requires a numeric vector" origin
    return addBits (op == "-") a b
  | "minimum" | "maximum" =>
    unless numeric do fail "extrema require numeric vectors" origin
    let less := lessBits signed a b
    return if op == "minimum" then chooseBits less a b else chooseBits less b a
  | "<" | ">" | "<=" | ">=" =>
    unless numeric do fail "ordering requires a numeric vector" origin
    let lt := if op == ">" || op == "<=" then lessBits signed b a else lessBits signed a b
    return [if op.endsWith "=" then .not lt else lt]
  | _ => fail s!"unsupported binary operation '{op}'" origin

/-- Reductions complement the final result once for NAND, NOR and XNOR. -/
def unaryBits (op : String) (numeric : Bool) (xs : List (Formula n)) (origin : Origin) :
    Result (List (Formula n)) := do
  match op with
  | "not" => return xs.map Formula.not
  | "??" => return [← single xs origin]
  | "-" | "abs" =>
    unless numeric do fail "negation requires a numeric vector" origin
    let neg := addBits true (List.replicate xs.length (.constant false)) xs
    if op == "abs" then return chooseBits (xs.headD (.constant false)) neg xs
    return neg
  | "and" | "nand" | "or" | "nor" | "xor" | "xnor" =>
    let gate := if op.endsWith "and" then Binary.and
      else if op == "or" || op == "nor" then .or else .xor
    let result := xs.foldl (Formula.binary gate) (.constant (gate == .and))
    return [if ["nand", "nor", "xnor"].contains op then .not result else result]
  | _ => fail s!"unsupported unary operation '{op}'" origin

/-- Static shifts and rotates are just wiring. Numeric arithmetic right
shifts extend the sign. Predefined array SLA and SRA repeat an endpoint. -/
def shiftBits (op : String) (numeric signed : Bool) (xs : List (Formula n)) (count : Int)
    (origin : Origin) : Result (List (Formula n)) := do
  if count < 0 && (op.startsWith "shift_" || op.startsWith "rotate_") then
    fail "shift count must be natural" origin
  if xs.isEmpty then return []
  let left := ["shift_left", "rotate_left", "sll", "sla", "rol"].contains op != (count < 0)
  if ["rotate_left", "rotate_right", "rol", "ror"].contains op then
    let k := count.natAbs % xs.length
    let i := if left then k else xs.length - k
    return xs.drop i ++ xs.take i
  let k := min count.natAbs xs.length
  let fill := if !numeric && ["sla", "sra"].contains op then
      if left then xs.getLast! else xs.head!
    else if signed && !left && !["sll","srl"].contains op then xs.head!
    else .constant false
  let pad := List.replicate k fill
  return if left then xs.drop k ++ pad else pad ++ xs.take (xs.length - k)

/-- A barrel shifter applies each power-of-two displacement selected by
the count. A large shift only needs one final fill stage. Large rotations
retain their residue modulo the vector length. -/
def barrel (op : String) (numeric signed : Bool) (xs count : List (Formula n))
    (origin : Origin) (reverse := false) : Result (List (Formula n)) := do
  if xs.isEmpty then return []
  if count.length > 32 then fail "shift count may exceed the INTEGER range" origin
  let move := fun bits (k : Nat) => shiftBits op numeric signed bits (if reverse then -(k : Int) else k) origin
  let rotate := ["rol", "ror", "rotate_left", "rotate_right"].contains op
  let mut result := xs
  let mut large := Formula.constant (n := n) false
  for bit in count.reverse, i in [:count.length] do
    let distance := if rotate then 2 ^ i % xs.length else 2 ^ i
    if distance == 0 then continue
    if distance >= xs.length then
      large := .binary .or large bit
      continue
    let moved ← move result distance
    result := chooseBits bit moved result
  if large == .constant false then return result
  return chooseBits large (← move xs xs.length) result

/-- A negative operator count reverses direction. The two's-complement
magnitude of the minimum count is interpreted as an unsigned distance. -/
def dynamicShift (op : String) (numeric signed negative : Bool) (xs count : List (Formula n))
    (origin : Origin) : Result (List (Formula n)) := do
  let forward ← barrel op numeric signed xs count origin
  if !negative then return forward
  if op.startsWith "shift_" || op.startsWith "rotate_" then
    fail "shift count must be natural" origin
  let magnitude ← unaryBits "-" true count origin
  let backward ← barrel op numeric signed xs magnitude origin true
  return chooseBits (count.headD (.constant false)) backward forward

/-- Scalar division uses the full scalar magnitude. If the denominator
does not fit, NUMERIC_STD returns zero before performing vector division.
The sign-preserving resize applies to the wider intermediate result. -/
def mixedDivision (op : String) (signed scalarLeft : Bool) (a b : List (Formula n))
    (origin : Origin) : Result (List (Formula n)) := do
  let width := if scalarLeft then b.length else a.length
  let result ← binaryBits op true signed a b origin
  let narrow := resizeBits signed width result
  if op != "/" then return narrow
  if !scalarLeft then
    if b.length ≤ width then return result
    let fit := equalBits b (resizeBits signed b.length (b.drop (b.length - width)))
    return chooseBits fit result (List.replicate width (.constant false))
  if !signed || a.length ≤ width then return narrow
  -- A scalar negative power of two divided by -1 overflows at the
  -- minimum intermediate width, even if its input wire was wider.
  let mut special := Formula.constant (n := n) false
  for i in [width:a.length] do
    let minimum := integerBits (-(2 ^ (i - 1) : Int)) a.length
    special := .binary .or special (equalBits a minimum)
  let overflow := Formula.binary .and special (equalBits b (integerBits (-1) width))
  return chooseBits overflow (integerBits (-(2 ^ (width-1) : Int)) width) narrow

end LeanVHDL.CircuitIR.Netlist.Lowering
