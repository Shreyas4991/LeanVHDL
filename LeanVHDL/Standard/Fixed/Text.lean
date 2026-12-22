/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Fixed.Conversions

/-!
# Binary, octal and hexadecimal fixed-point text

Formatting aligns digits on the binary point, independently padding
the integral and fractional fields. Reading uses the requested range
and returns the unconsumed characters for a subsequent TEXTIO call.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Fixed

/-- Number of bits represented by one digit of a string or TEXTIO operation. -/
private def group (name : String) : Nat :=
  if name.contains "hstring" || ["hread", "hwrite"].contains name then 4
  else if name.contains "ostring" || ["oread", "owrite"].contains name then 3
  else 1

/-- Convert the IR's character positions to a Lean string. -/
private def text (value : Value) : Except String String := do
  let .array xs := value | throw "expected a string"
  let chars ← xs.mapM fun v => do
    let .enumeration n := v | throw "expected a character"
    return Char.ofNat n
  return String.ofList chars

/-- Round the number of bits up to a whole number of digits. -/
def digits (width size : Nat) : Nat := (width + size - 1) / size

/-- Fixed-point output includes at least one digit on each side of the
point, even when the operand contains only whole or fractional bits. -/
def formatText (name : String) (signed : Bool) (w : Word) : Except String String := do
  if w.bits.isEmpty then return ""
  let size := group name
  let op := if size == 4 then "to_hstring" else if size == 3 then "to_ostring" else "to_string"
  let whole := max 1 (digits (w.format.hi + 1).toNat size) * size
  let fraction := max 1 (digits (-w.format.lo).toNat size) * size
  let f : Format := ⟨Int.ofNat whole - 1, -Int.ofNat fraction⟩
  -- STD_LOGIC_1164 fills a partial leading digit with Z when its
  -- first bit is Z. This also applies to an unsigned integral field.
  let padSign := signed || w.bits.head? == some (bit .z)
  let xs := (extend w padSign f).bits
  let pad := w.bits.getLastD (bit .zero)
  let trailing := (w.format.lo - f.lo).toNat
  let xs := if (Numeric.decode false [pad]).isNone then
      xs.take (xs.length - trailing) ++ List.replicate trailing pad else xs
  let render := fun bits => do
    let some v := IEEE.evaluate op Builtin.logicVector Builtin.string [.array bits]
      | throw "invalid fixed-point digit"
    text v
  return (← render (xs.take whole)) ++ "." ++ (← render (xs.drop whole))

/-- A binary digit can carry any logic level. A grouped X or Z applies
to every represented position. -/
def digit (size : Nat) (c : Char) : Option (List Value) := do
  if size == 1 then return [bit (← Logic.ofChar? c)]
  if c == 'X' || c == 'Z' then return List.replicate size (bit (← Logic.ofChar? c))
  let n ← "0123456789ABCDEF".toList.idxOf? c.toUpper
  guard (n < 2 ^ size)
  return Numeric.encode size n

/-- A grouped read can succeed while dropping nonzero fractional bits.
Invalid sign padding instead consumes the field and leaves the word undefined. -/
structure FieldRead where
  /-- Retained bits if the field and leading padding were valid. -/
  word : Option Word := none
  /-- Unconsumed suffix of the input line. -/
  rest : String
  /-- Excess high bits on failure or discarded low ones on success. -/
  truncated : Bool := false

/-- Read exactly the requested digit positions, allowing underscores and an
optional correctly placed point. Verify sign padding before dropping it. -/
def readField (name : String) (signed : Bool) (f : Format) (source : String) :
    FieldRead := Id.run do
  let size := group name
  let full := if size == 1 then f else
    Format.mk (Int.ofNat (max 1 (digits (f.hi + 1).toNat size) * size) - 1)
      (-Int.ofNat (digits (-f.lo).toNat size * size))
  let mut remaining := source.toList.dropWhile fun c => c.isWhitespace || c.toNat == 160
  let mut bits := #[]
  let mut point := false
  let mut separator := false
  for c in remaining do
    if bits.size == full.width then break
    remaining := remaining.drop 1
    if c == '_' then
      if separator || bits.isEmpty then return {rest := String.ofList remaining}
      separator := true
    else if c == '.' then
      if point || full.hi - bits.size != -1 then return {rest := String.ofList remaining}
      point := true
      separator := false
    else
      let some d := digit size c | return {rest := String.ofList remaining}
      bits := bits ++ d.toArray
      separator := false
  let rest := String.ofList remaining
  if bits.size != full.width then return {rest}
  let skip := (full.hi - f.hi).toNat
  let high := if signed then bits[skip]?.getD (bit .zero) else bit .zero
  if !(bits.toList.take skip).all (· == high) then return {rest, truncated := true}
  let field := bits.toList.drop skip
  return {
    word := some ⟨f, field.take f.width⟩
    rest
    truncated := (field.drop f.width).contains (bit .one) }

/-- String conversions and floating-point readers need only the value and suffix. -/
def readText (name : String) (signed : Bool) (f : Format) (source : String) :
    Option Word × String :=
  let field := readField name signed f source
  (field.word, field.rest)

/-- Resolve explicit and inferred widths for the FROM_*STRING family. -/
def fromText (op : String) (signed : Bool) (args : List Input) : Except String Output := do
  let a :: more := args | throw "missing input string"
  let source ← text a.value
  let f ← if more.isEmpty then do
      let fields := (source.replace "_" "").splitOn "."
      let size := group op
      let whole := (fields.headD "").length * size
      let fraction := (fields[1]?.getD "").length * size
      pure (Format.mk (Int.ofNat whole - 1) (-Int.ofNat fraction))
    else pure (← destination more).1
  f.check
  if f.width == 0 then return empty.output
  let (some w, _) := readText op signed f source | do
    return {
      value := .array (List.replicate f.width (bit .u)), format := some f,
      message := some s!"{op}: Bad string {source}", kind := .assertionError}
  return w.output

end LeanVHDL.ResolvedCore.Semantic.Fixed
