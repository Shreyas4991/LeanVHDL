/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Floating.Arithmetic

/-!
# Conversions between floating-point and VHDL numeric types

Overload resolution distinguishes raw logic bits, integer coefficients,
fixed-point operands and size templates. The conversion code keeps these
interpretations separate and passes the result range to the enclosing call.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Floating

open Fixed (Input Output Format Word bit)

/-- Width parameters are positive even though fraction indices are negative. -/
def destination (args : List Input) : Except String (Format × List Input) := do
  let a :: more := args | throw "missing floating-point size"
  if let some f := a.format then
    validate f
    return (f, more)
  let b :: styles := more | throw "missing floating-point fraction width"
  let f : Format := ⟨← a.integer, -(← b.integer)⟩
  validate f
  return (f, styles)

/-- The three standard precisions are named subtypes of the same array type. -/
def resizing (op : String) (w : Word) (args : List Input) (p : Policy) : Except String Output := do
  let (f, styles) ← match op with
    | "to_float32" => pure (Format.mk 8 (-23), args)
    | "to_float64" => pure (Format.mk 11 (-52), args)
    | "to_float128" => pure (Format.mk 15 (-112), args)
    | _ => destination args
  let [r,c,i,d] := styles | throw "invalid floating-point resize options"
  resize w f (← options p [r,c,d]) (flag i)

/-- Convert a scalar, a numeric array, or a bit-for-bit logic vector. -/
def toFloat (library : Library) (a : Input) (args : List Input) (p : Policy) :
    Except String Output := do
  let (f, styles) ← destination args
  let p ← match styles with
    | [] => pure p
    | [r] => pure {p with round := ← rounding r.value}
    | [r,d] => pure {p with round := ← rounding r.value, denorm := flag d}
    | _ => throw "invalid TO_FLOAT options"
  match a.value with
  | .number n =>
    let n ← if a.type == Builtin.real || a.type == Builtin.universalReal then realValue n else pure n
    -- TEST_BOUNDARY classifies magnitudes below the smallest
    -- representable subnormal as zero before converting the fraction.
    if p.denorm && f.hi ≤ 11 && n != 0 &&
        (if n < 0 then -n else n) < Fixed.weight (1 - bias f + f.lo) then
      return pack f (n < 0) 0 0
    return encode f n p
  | .array xs =>
    if xs.isEmpty then return Fixed.empty.output
    if a.type == Builtin.logicVector then
      unless xs.length == f.width do throw "TO_FLOAT logic vector length differs from format"
      return Word.output ⟨f, xs⟩
    if let some signed := Fixed.signed? library a.type then
      let some n := (← a.word).number signed | return Fixed.unknown f
      return encode f n p
    let some n := Numeric.decode (a.type == Builtin.signed) xs | return Fixed.unknown f
    return encode f (Rat.ofInt n) p
  | _ => throw "invalid TO_FLOAT operand"

/-- Use the target REAL bound in the embedded STANDARD declaration. -/
private def realLimit : Rat := Rat.ofInt (179769313486232 * 10 ^ 294)

/-- NaNs and unknown operands convert to zero. Infinities map to the
corresponding endpoints of the destination scalar type. -/
def scalar (op : String) (w : Word) (args : List Input) (p : Policy) : Except String Output := do
  let [r,c] := args | throw "missing scalar conversion options"
  if op == "to_real" then
    let n ← decode w (← options p [r,c])
    let value ← if n.inf then pure (if n.neg then -realLimit else realLimit) else realValue n.value
    unless -realLimit ≤ value && value ≤ realLimit do throw "floating-point value outside REAL range"
    return {value := .number value}
  let n ← decode w {p with check := flag c}
  let mode ← rounding r.value
  let magnitude := if n.neg then -n.value else n.value
  -- In TO_INTEGER directed rounding tests only the first discarded bit.
  let tail := magnitude - Rat.ofInt magnitude.floor
  let value := if mode == .nearest then Fixed.nearestEven magnitude
    else if tail ≥ 1/2 && mode == (if n.neg then .down else .up) then magnitude.ceil
    else magnitude.floor
  let result := if n.inf then (if n.neg then -2147483648 else 2147483647)
    else if n.neg then -value else value
  unless -2147483648 ≤ result && result ≤ 2147483647 do throw "floating-point value outside INTEGER range"
  return {value := .number (Rat.ofInt result)}

/-- Numeric outputs are descending zero-based vectors. Unsigned conversion
clips negative inputs to zero and signed conversion saturates at either end. -/
def numeric (signed : Bool) (w : Word) (args : List Input) (p : Policy) : Except String Output := do
  let [size,r,c] := args | throw "missing numeric conversion options"
  let count ← match size.value with
    | .array xs => pure (Int.ofNat xs.length)
    | _ => size.integer
  unless count ≥ 0 && count ≤ 100000 do throw "unsupported vector length"
  let width := count.toNat
  if width == 0 then return {value := .array []}
  let n ← decode w {p with check := flag c}
  if n.nan || n.cls == .isX then return {value := .array (List.replicate width (bit .x))}
  let (lo, hi) := Fixed.limits signed width
  let mode ← rounding r.value
  -- FLOAT_TO_UNSIGNED first copies the leading bit and at most
  -- SIZE-1 fraction bits. Its three rounding bits are appended only
  -- after that copy. Low source bits beyond this register are lost.
  let quantum := Fixed.weight (binade w.format n - Int.ofNat width + 1)
  let x := Rat.ofInt (magnitude n / quantum).floor * quantum
  let retained := Rat.ofInt (x * 8).floor / 8
  let q := if mode == .nearest then Fixed.nearestEven retained
    else if retained - Rat.ofInt retained.floor ≥ 1/2 &&
        mode == (if n.neg then .down else .up) then retained.ceil else retained.floor
  let v := if n.inf then (if n.neg then lo else hi) else if n.neg then -q else q
  return {value := .array (Numeric.encode width (max lo (min hi v)))}

/-- Convert at the target fixed-point scale with the package's three
extra fractional places, including signed and unsigned saturation. -/
def toFixed (signed : Bool) (w : Word) (args : List Input) (p : Policy) : Except String Output := do
  let (f, styles) ← Fixed.destination args
  let [o,r,c,d] := styles | throw "missing fixed-point conversion options"
  let n ← decode w (← options p [c,d])
  if n.nan || n.cls == .isX then return Fixed.unknown f
  let (lo,hi) := Fixed.limits signed f.width
  if signed && n.inf then return (Fixed.encode true f (if n.neg then lo else hi)).output
  if !signed && n.neg then return (Fixed.encode false f 0).output
  let style ← Fixed.options {} [o,r]
  -- Clamp the magnitude before restoring the sign. Only the subsequent
  -- RESIZE applies the caller's overflow policy, including wrap on carry.
  let extra : Format := ⟨f.hi, f.lo - 3⟩
  extra.check
  let limit := (Fixed.limits signed extra.width).2
  let q := if n.inf then limit else min limit (magnitude n / Fixed.weight extra.lo).floor
  let full := Fixed.encode signed extra (if n.neg then -q else q)
  return (Fixed.resize full signed f style).output

/-- NORMALIZE uses an exponent one below the conventional unbiased
exponent. The binary point of an UNSIGNED fraction depends on NGUARD. -/
def normalize (args : List Input) (p : Policy) : Except String Output := do
  let a :: b :: sign :: sticky :: more := args | throw "missing NORMALIZE operands"
  let (f, styles) ← destination more
  let [r,d,g] := styles | throw "missing NORMALIZE options"
  let guards ← g.integer
  unless guards ≥ 0 && guards ≤ 100000 do throw "invalid guard count"
  let .array xs := a.value | throw "invalid fraction"
  let .array ys := b.value | throw "invalid exponent"
  let some e := Numeric.decode true ys | return Fixed.unknown f
  let some q := Numeric.decode false xs | return Fixed.unknown f
  let some s := Numeric.decode false [sign.value] | return Fixed.unknown f
  let some t := Numeric.decode false [sticky.value] | return Fixed.unknown f
  let scale := e + 1 + (a.format.map (·.lo)).getD (f.lo - guards)
  unless scale.natAbs ≤ 200000 do throw "NORMALIZE exponent out of range"
  let x := Rat.ofInt q * Fixed.weight scale
  let mode ← rounding r.value
  let p := {p with round := if guards == 0 then .zero else mode, denorm := flag d}
  return encode f (if s == 1 then -x else x) p (s == 1) (t == 1)

end LeanVHDL.ResolvedCore.Semantic.Floating
