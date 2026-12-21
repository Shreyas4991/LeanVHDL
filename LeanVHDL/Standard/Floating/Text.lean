/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Floating.Core

/-!
# Floating-point text conversion

Binary text separates the sign, exponent and fraction with colons.
Octal and hexadecimal representations group the entire word from the
right. The string functions and TEXTIO procedures share the same codec.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Floating

open Fixed (Input Output Format Word bit)

/-- Select the number of bits represented by one digit. -/
private def group (name : String) : Nat :=
  if name.contains "hstring" || name.startsWith "h" then 4
  else if name.contains "ostring" || name.startsWith "o" then 3
  else 1

/-- Decode a STANDARD.STRING value in element order. -/
def text (v : Value) : Except String String := do
  let .array xs := v | throw "expected a string"
  let chars ← xs.mapM fun x => do
    let .enumeration n := x | throw "expected a character"
    return Char.ofNat n
  return String.ofList chars

/-- Convert a packed word to its binary, octal or hex display form. -/
def formatText (name : String) (w : Word) : Except String String := do
  let size := group name
  if size != 1 then
    let op := if size == 4 then "to_hstring" else "to_ostring"
    let some v := IEEE.evaluate op Builtin.logicVector Builtin.string [.array w.bits]
      | throw "invalid floating-point digit"
    return ← text v
  -- TO_STRING also displays recovery values such as FLOAT(3 downto 0).
  w.format.check
  unless w.format.hi ≥ 0 && w.format.lo ≤ 0 && w.bits.length == w.format.width do
    throw "invalid floating-point display range"
  let chars ← w.bits.mapM fun x => do
    let .enumeration n := x | throw "expected a logic value"
    let some level := Logic.all[n]? | throw "invalid logic code"
    return level.toChar
  let sign :: rest := chars | throw "missing sign bit"
  let width := w.format.hi.toNat
  return String.singleton sign ++ ":" ++ String.ofList (rest.take width) ++ ":" ++
    String.ofList (rest.drop width)

/-- A floating TEXTIO read keeps the unconsumed suffix on failure. The
overload with GOOD suppresses the diagnostic but performs the same read. -/
structure ReadResult where
  /-- The decoded word, absent when the field is invalid. -/
  word : Option Word
  /-- Characters still in the LINE after the read. -/
  rest : String
  /-- Package report text for the overload without GOOD. -/
  diagnostic : Option String := none

/-- Preserve the package body's spelling and punctuation for diagnostic comparisons. -/
private def failed (name rest reason : String) : ReadResult :=
  ⟨none, rest, some s!":ieee:float_generic_pkg:{name.toUpper}: {reason}"⟩

/-- Grouped digits with a point are aligned at the exponent/fraction
boundary. A leading sign digit and colon put the sign in a separate
field. Restrict punctuation detection to the current token so that a
later read sees its own field intact. -/
private def grouped (name : String) (f : Format) (count : Nat)
    (input : List Char) : Option ReadResult := Id.run do
  let mut digits := 0
  let mut colon := false
  let mut dot := false
  for c in input do
    if digits == count || c.isWhitespace || c.toNat == 160 then break
    if c == ':' then colon := true
    else if c == '.' then dot := true
    else if c != '_' then digits := digits + 1
  let source := String.ofList input
  if digits != count then
    let radix := if group name == 3 then "octal" else "hex"
    return some (failed name source
      s!"short string encounted: {source} needs to have {count} valid {radix} characters.")
  let fieldResult := fun word rest => match word with
    | some w => ReadResult.mk (some w) rest none
    | none => failed name rest ("error encounted reading STRING " ++ rest)
  if colon then
    let sign :: ':' :: rest := input | return some (failed name source "End of string encountered")
    if (Fixed.digit (group name) sign).isNone then
      return some (failed name (String.ofList input.tail) "End of string encountered")
    if sign != '0' && sign != '1' then
      return some (failed name (String.ofList input.tail) "Illegal sign bit STRING encounted ")
    let field := rest.takeWhile fun c => !c.isWhitespace && c.toNat != 160
    let text := String.ofList (field.map fun c => if c == ':' then '.' else c)
    let (word, suffix) := Fixed.readText name false ⟨f.hi - 1, f.lo⟩ text
    let head := if sign == '1' then bit .one else bit .zero
    let consumed := field.length - suffix.length
    return some (fieldResult (word.map fun w => ⟨f, head :: w.bits⟩) (String.ofList (rest.drop consumed)))
  if dot then
    let (word, rest) := Fixed.readText name false f source
    return some (fieldResult word rest)
  return none

/-- Read a field and leave the unconsumed suffix available for the
next read. A failed parse is observable via the GOOD parameter. -/
def readField (name : String) (f : Format) (source : String) : ReadResult := Id.run do
  let size := group name
  let count := (f.width + size - 1) / size
  let mut remaining := source.toList.dropWhile fun c => c.isWhitespace || c.toNat == 160
  if count == 0 then return ⟨some ⟨f, []⟩, String.ofList remaining, none⟩
  let invalid := fun rest =>
    if size > 1 then failed name rest "Error encounted during read"
    else ReadResult.mk none rest none
  if size > 1 then
    if let some result := grouped name f count remaining then return result
  let mut bits := #[]
  let mut underscore := false
  for c in remaining do
    if bits.size == count * size then break
    remaining := remaining.drop 1
    if c == '_' then
      if underscore || (size == 1 && bits.size == f.hi.toNat) then
        return invalid (String.ofList remaining)
      underscore := true
    else if c == ':' || c == '.' then
      underscore := false
    else
      let some d := Fixed.digit size c | return invalid (String.ofList remaining)
      bits := bits ++ d.toArray
      underscore := false
  let rest := String.ofList remaining
  if bits.size != count * size then return invalid rest
  let padding := bits.size - f.width
  if (bits.toList.take padding).contains (bit .one) then return failed name rest "Vector truncated."
  return ⟨some ⟨f, bits.toList.drop padding⟩, rest, none⟩

/-- The FROM_*STRING functions issue their own assertion on a failed field. -/
def readText (name : String) (f : Format) (source : String) : Option Word × String :=
  let field := readField name f source
  (field.word, field.rest)

end LeanVHDL.ResolvedCore.Semantic.Floating
