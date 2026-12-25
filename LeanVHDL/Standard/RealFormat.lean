/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL.Standard.Decimal

/-!
# Formatting REAL values with a conversion specification

STANDARD.TO_STRING and TEXTIO.WRITE use the same conversions. The parser
accepts one bounded conversion and the renderer rounds an exact rational
once at the requested decimal place. No format reaches a native printf.
-/

namespace LeanVHDL.ResolvedCore.Semantic.RealFormat

/-- Components of one checked decimal conversion. -/
private structure Spec where
  /-- Formatting flags, independent of order. -/
  flags : List Char
  /-- Minimum total width including sign and exponent. -/
  width : Nat
  /-- Fractional places for E and F, significant digits for G. -/
  precision : Nat
  /-- Conversion letter with the requested case. -/
  code : Char

/-- Bound field widths during parsing, before allocating padding or powers of ten. -/
private def decimal (digits : List Char) (limit : Nat) : Except String Nat := do
  let mut n := 0
  for c in digits do
    n := n * 10 + (c.toNat - '0'.toNat)
    if n > limit then throw "REAL format exceeds the output limit"
  return n

/-- Reject dynamic widths, length modifiers, extra text and nondecimal conversions. -/
private def parse (format : String) (limit : Nat) : Except String Spec := do
  let '%' :: rest := format.toList | throw "expected a REAL conversion beginning with %"
  let (flags, rest) := rest.span (fun c => "-+ #0".toList.contains c)
  let (digits, rest) := rest.span Char.isDigit
  let width ← decimal digits limit
  let (precision, rest) ← match rest with
    | '.' :: xs => do
      let (digits, rest) := xs.span Char.isDigit
      pure (← decimal digits (min limit 10000), rest)
    | _ => pure (6, rest)
  let [code] := rest | throw "expected one REAL conversion"
  unless "eEfFgG".toList.contains code do throw "unsupported REAL conversion"
  return {flags, width, precision, code}

/-- Repeat a single padding character. -/
private def pad (c : Char) (n : Nat) := String.ofList (List.replicate n c)

/-- Split a rounded integer at the requested position. -/
private def point (digits : Nat) (places : Nat) (alternate : Bool) : String := Id.run do
  let text := toString digits
  if places == 0 then return text ++ if alternate then "." else ""
  let full := pad '0' (places + 1 - text.length) ++ text
  return (full.dropEnd places).toString ++ "." ++ (full.takeEnd places).toString

/-- Compute a rounded mantissa and its decimal exponent, including a carry
that changes the choice of notation for G. The input is nonnegative. -/
private def scaled (value : Rat) (places : Nat) : Nat × Int := Id.run do
  if value == 0 then return (0, 0)
  let mut e := Int.ofNat (toString value.num.natAbs).length - Int.ofNat (toString value.den).length
  let power := (10 : Rat) ^ e.natAbs
  let mut mantissa := if e < 0 then value * power else value / power
  if mantissa < 1 then
    mantissa := mantissa * 10
    e := e - 1
  let n := (Fixed.nearestEven (mantissa * 10 ^ places)).toNat
  return if n ≥ 10 ^ (places + 1) then (n / 10, e + 1) else (n, e)

/-- Remove trailing fractional zeroes but keep integral zeroes. -/
private def compact (text : String) (trim : Bool) : String := Id.run do
  if !trim || !text.contains "." then return text
  let result := text.dropEndWhile (· == '0')
  return (result.dropEndWhile (· == '.')).toString

/-- Render the magnitude. Exponents always include a sign and two or more digits. -/
private def magnitude (value : Rat) (spec : Spec) : String := Id.run do
  let alt := spec.flags.contains '#'
  if spec.code.toLower == 'f' then
    let n := Fixed.nearestEven (value * 10 ^ spec.precision)
    return point n.toNat spec.precision alt
  let general := spec.code.toLower == 'g'
  let places := if general then spec.precision - 1 else spec.precision
  let (digits, e) := scaled value places
  if general && -4 ≤ e && e ≤ Int.ofNat places then
    return compact (point digits (Int.ofNat places - e).toNat alt) (!alt)
  let suffix := if spec.code.isUpper then "E" else "e"
  let power := toString e.natAbs
  return compact (point digits places alt) (general && !alt) ++ suffix ++
    (if e < 0 then "-" else "+") ++ pad '0' (2 - power.length) ++ power

/-- Convert a finite REAL using §5.2.5. Apply sign and field padding last. -/
def render (value : Rat) (format : String) (limit := 100000) : Except String String := do
  let spec ← parse format limit
  let sign := if value < 0 then "-" else if spec.flags.contains '+' then "+"
    else if spec.flags.contains ' ' then " " else ""
  let body := magnitude (if value < 0 then -value else value) spec
  if sign.length + body.length > limit then throw "REAL formatted value exceeds the output limit"
  let count := spec.width - (sign.length + body.length)
  if spec.flags.contains '-' then return sign ++ body ++ pad ' ' count
  if spec.flags.contains '0' then return sign ++ pad '0' count ++ body
  return pad ' ' count ++ sign ++ body

end LeanVHDL.ResolvedCore.Semantic.RealFormat
