/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import Std

/-!
# VHDL-2008 bit string literals

Expansion produces characters before the surrounding array type is known.
A non-digit such as 'Z' is repeated in its original case. The ordinary string
literal resolver checks each resulting character against the element type.
-/

namespace LeanVHDL.ResolvedCore.Semantic.BitString

/-- Bound allocation before padding or expanding an untrusted source token. -/
private def limit : Nat := 100000

/-- Parse the optional decimal length separately from the base specifier. -/
private def length? (text : String) : Except String (Option Nat) := do
  if text.isEmpty then return none
  if text.endsWith "_" || text.contains "__" then throw "invalid bit string length separator"
  let some n := (text.replace "_" "").toNat? | throw "expected decimal bit string length"
  if n > limit then throw "bit string length exceeds the resource limit"
  return some n

/-- Expand one digit, preserving characters outside the indicated radix. -/
private def digit (width : Nat) (c : Char) : List Char := Id.run do
  let upper := c.toUpper
  let n := if c.isDigit then c.toNat - '0'.toNat
    else if 'A' ≤ upper && upper ≤ 'F' then upper.toNat - 'A'.toNat + 10 else 16
  if n ≥ 2^width then return List.replicate width c
  return (List.range width).reverse.map fun i => if n.testBit i then '1' else '0'

/-- Decimal expansion uses the minimum width. Zero has a null expansion. -/
private def expand (base digits : String) : Except String (List Char) := do
  if base == "d" then
    let significant := digits.toList.dropWhile (· == '0')
    if significant.length > limit / 3 then throw "decimal bit string exceeds the resource limit"
    if significant.isEmpty then return []
    let some n := (String.ofList significant).toNat? | throw "decimal bit strings require decimal digits"
    if n.log2 ≥ limit then throw "decimal bit string exceeds the resource limit"
    return Nat.toDigits 2 n
  let width ← match base with
    | "b" | "ub" | "sb" => pure 1
    | "o" | "uo" | "so" => pure 3
    | "x" | "ux" | "sx" => pure 4
    | _ => throw "invalid bit string base"
  if width * digits.length > limit then throw "expanded bit string exceeds the resource limit"
  return digits.toList.flatMap (digit width)

/-- Sign extension copies the first character. Truncation must be reversible
by the corresponding extension, including for nonbinary characters. -/
private def resize (signed : Bool) (bits : List Char) (size : Nat) : Except String (List Char) := do
  let width := bits.length
  if width == size then return bits
  if signed && (width == 0 || size == 0) then throw "signed resizing requires a sign character"
  if width < size then
    let fill := if signed then bits.headD '0' else '0'
    return List.replicate (size - width) fill ++ bits
  let kept := bits.drop (width - size)
  let fill := if signed then kept.headD '0' else '0'
  unless (bits.take (width - size)).all (· == fill) do
    throw "bit string truncation would discard significant characters"
  return kept

/-- Interpret the spelling of a lexer-validated token according to §15.8. -/
def decode (text : String) : Except String String := do
  let (spec, quoted) := text.toList.span (· != '"')
  let '"' :: rest := quoted | throw "missing bit string delimiter"
  let (size, radix) := spec.span (fun c => c.isDigit || c == '_')
  let length ← length? (String.ofList size)
  let base := (String.ofList radix).toLower
  let digits := (String.ofList rest.dropLast).replace "_" "" |>.replace "\"\"" "\""
  let bits ← expand base digits
  let some n := length | return String.ofList bits
  return String.ofList (← resize (base.startsWith "s") bits n)

end LeanVHDL.ResolvedCore.Semantic.BitString
