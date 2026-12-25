/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL.ResolvedCore.Resolve
import LeanVHDL.Standard.RealFormat
import LeanVHDL.Time

/-!
# Scalar text conversions

IMAGE, VALUE and the scalar TO_STRING overloads share the same nominal
types and declared physical units. Conversion works on VHDL character
positions and the exact numeric value carried by the semantic model.
-/

namespace LeanVHDL.ResolvedCore.Semantic.ScalarText

/-- Encode a string using STANDARD.CHARACTER positions. -/
def encode (s : String) : Value :=
  .array (s.toList.map fun c => .enumeration c.toNat)

/-- Reject values outside the declared CHARACTER repertoire. -/
def decode (v : Value) : Option String := do
  let .array chars := v | none
  let mut result := ""
  for item in chars do
    let .enumeration i := item | none
    guard (i < 256)
    result := result.push (Char.ofNat i)
  return result

/-- Physical images use the primary unit. IMAGE quotes character
literals while TO_STRING returns the character itself. -/
def image (library : Library) (type : TypeId) (value : Value) (quote := true) : Option String := do
  match (← library.types[type.index]?).shape, value with
  | .enumeration entries, .enumeration i =>
    let literal ← entries[i]?
    if !quote then
      if type == Builtin.character then return String.singleton (Char.ofNat i)
      if let .characterLiteral c := literal then return String.singleton c
      if let .identifier (.extended name) := literal then
        return ((name.drop 1).dropEnd 1).toString.replace "\\\\" "\\"
    return literal.simpleName
  | .integer, .number n =>
    guard (n.den == 1)
    return toString n.num
  | .real, .number n => return Decimal.scientific n (!quote)
  | .physical units, .number n =>
    guard (n.den == 1)
    let primary ← units.head?
    let unit ← library.names.declarations[primary.declaration.index]?
    return s!"{n.num} {unit.name.simpleName}"
  | _, _ => none

/-- Parse a signed numeric coefficient, retaining the distinction between
integer and real literal syntax even for mathematically integral values. -/
private def coefficient (tokens : List VHDLFrontEnd.CST.Token) : Option (Rat × Bool) := do
  let (negative, rest) := match tokens with
    | sign :: rest => if ["+", "-"].contains sign.text then (sign.text == "-", rest) else (false, tokens)
    | [] => (false, [])
  let [token] := rest | none
  guard (token.kind == .numeric && (rest.length == tokens.length || token.leading.isEmpty))
  let (n,d) ← numericRatio? token.text
  return (Rat.ofInt (if negative then -n else n) / Rat.ofInt d, token.text.contains ".")

/-- Decode a complete literal. Lexing preserves case in character literals
and extended identifiers. Trailing tokens are rejected. -/
def value (library : Library) (type : TypeId) (source : Value) : Option Value := do
  let text ← decode source
  let source ← (VHDLFrontEnd.lex text).toOption
  guard (source.all fun token => !token.leading.contains "--" && !token.leading.contains "/*")
  let tokens := source.toList.filter (·.kind != .eof)
  match (← library.types[type.index]?).shape with
  | .enumeration entries =>
    let [token] := tokens | none
    let key := (Names.Designator.ofToken token).key
    let position := entries.findIdx (·.key == key)
    guard (position < entries.length)
    return .enumeration position
  | .integer =>
    let (n, false) ← coefficient tokens | none
    guard (n.den == 1)
    return .number n
  | .real =>
    let (n, true) ← coefficient tokens | none
    return .number (← (Binary64.quantize n).toOption)
  | .physical units =>
    let tag ← tokens.getLast?
    guard (tokens.length == 1 || !tag.leading.isEmpty)
    let key := (Names.Designator.ofToken tag).key
    let unit ← units.find? fun u =>
      library.names.declarations[u.declaration.index]?.any (·.name.key == key)
    let n ← if tokens.length == 1 then pure 1 else pure (← coefficient tokens.dropLast).1
    let amount := n * unit.scale
    return .number (Rat.ofInt (if amount < 0 then amount.ceil else amount.floor))
  | _ => none

/-- Select the scalar overload by argument profile. -/
def toStringValue (library : Library) (type : TypeId) (args : List Value) : Option Value := do
  match args with
  | [arg] => return encode (← image library type arg false)
  | [.number n, .number digits] =>
    if type == Builtin.time then
      let unit ← TimeUnit.all.find? (fun u => digits == u.scaleFs)
      guard (n.den == 1)
      return encode (TimeUnit.formatTime n.num unit)
    guard (type == Builtin.real && digits.den == 1 && 0 ≤ digits && digits ≤ 10000)
    return encode (if digits == 0 then Decimal.scientific n true else Decimal.fixed n digits.num.toNat)
  | [.number n, format] =>
    guard (type == Builtin.real)
    return encode (← (RealFormat.render n (← decode format)).toOption)
  | _ => none

end LeanVHDL.ResolvedCore.Semantic.ScalarText
