/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Basic

/-!
# Reading and formatting STD.TEXTIO fields

A read returns the converted value and the unconsumed suffix together. A
failed conversion leaves the entire input line available for another read.
The resolved VHDL type selects the conversion, even when two types share a
runtime representation. All decimal calculations use exact rational numbers.
-/

namespace LeanVHDL.Simulation.TextIO

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Store a VHDL string in array order, using CHARACTER positions. -/
def characters (text : String) : Value :=
  .array (text.toList.map fun c => .enumeration c.toNat)

/-- Decode the string designated by a LINE. An unallocated line starts empty. -/
def lineText (line : Value) (origin : Origin) : Result String := do
  if line == .null_ then return ""
  let .array items := line | errorAt origin .typeMismatch "expected a TEXTIO line"
  let mut result := ""
  for item in items do
    let .enumeration n := item | errorAt origin .typeMismatch "expected CHARACTER"
    if n > 255 then errorAt origin .invalidLiteral "invalid CHARACTER in TEXTIO line"
    result := result.push (Char.ofNat n)
  return result

/-- TEXTIO skips space, horizontal tab and nonbreaking space before tokens. -/
private def blank (c : Char) : Bool :=
  c == ' ' || c == '\t' || c.toNat == 160

/-- Scan one abstract literal using the same exact decoder as source literals.
The caller handles the sign and the optional physical unit. -/
private def abstractField (source : List Char) (type : TypeId) :
    Option (Rat × List Char) := do
  let digit := fun (c : Char) => c.isDigit || c == '_'
  let whole := source.takeWhile digit
  guard (!whole.isEmpty && whole.length ≤ 1024)
  let mut rest := source.drop whole.length
  let mut token := String.ofList whole
  if rest.head? == some '#' then
    let body := (rest.drop 1).takeWhile (· != '#')
    guard (body.length ≤ 1024)
    rest := rest.drop (body.length + 1)
    guard (rest.head? == some '#')
    token := token ++ "#" ++ String.ofList body ++ "#"
    rest := rest.drop 1
  else if type != Builtin.integer && rest.head? == some '.' then
    let fraction := (rest.drop 1).takeWhile digit
    guard (fraction.length ≤ 1024)
    token := token ++ "." ++ String.ofList fraction
    rest := rest.drop (fraction.length + 1)
  let hasPoint := token.contains '.'
  guard (type == Builtin.time || hasPoint == (type == Builtin.real))
  if rest.head?.any (fun c => c.toLower == 'e') then
    rest := rest.drop 1
    token := token.push 'e'
    if rest.head?.any (fun c => c == '+' || c == '-') then
      let sign ← rest.head?
      guard (hasPoint || sign == '+')
      token := token.push sign
      rest := rest.drop 1
    let exponent := rest.takeWhile digit
    guard (exponent.length ≤ 1024)
    token := token ++ String.ofList exponent
    rest := rest.drop exponent.length
  let (n, d) ← numericRatio? token
  return ((n : Rat) / d, rest)

/-- Read a signed number or a TIME field. A unit alone denotes one unit.
Discard fractions of the primary unit before applying a unary minus (§5.2.4.1). -/
private def numericField (source : List Char) (type : TypeId) :
    Option (Rat × List Char) := do
  let negative := source.head? == some '-'
  let input := if negative || source.head? == some '+' then source.drop 1 else source
  let sign : Rat := if negative then -1 else 1
  if type == Builtin.time then
    let (magnitude, tail) ← if input.head?.any Char.isAlpha then pure (1, input) else do
      let (n, rest) ← abstractField input type
      guard (rest.head?.any blank)
      pure (n, rest.dropWhile blank)
    let name := tail.takeWhile fun c => c.isAlphanum || c == '_'
    let unit ← TimeUnit.parse? (String.ofList name)
    let fs := sign * (magnitude * unit.scaleFs).floor
    guard (-9223372036854775808 ≤ fs && fs ≤ 9223372036854775807)
    return (fs, tail.drop name.length)
  let (magnitude, rest) ← abstractField input type
  let n := sign * magnitude
  guard (type == Builtin.real || (type == Builtin.integer && -2147483648 ≤ n && n ≤ 2147483647))
  return (n, rest)

/-- Number of bits represented by one digit of the selected procedure. -/
private def groupSize (name : String) : Nat :=
  if name == "hread" || name == "hwrite" then 4
  else if name == "oread" || name == "owrite" then 3
  else 1

/-- Read a fixed-width vector, allowing separators between digits. Reject
padding that does not extend the retained sign bit or unsigned zero. -/
private def vector (name : String) (width : Nat) (source : List Char) (signed : Bool) :
    Option (Value × List Char) := do
  let size := groupSize name
  let count := (width + size - 1) / size
  let mut rest := source
  let mut bits := []
  for i in [:count] do
    if i > 0 && rest.head? == some '_' then rest := rest.drop 1
    let c ← rest.head?
    let digit ← "0123456789ABCDEF".toList.idxOf? c.toUpper
    guard (digit < 2 ^ size)
    rest := rest.drop 1
    for j in [:size] do
      bits := Value.enumeration ((digit >>> (size - j - 1)) % 2) :: bits
  let extra := bits.drop width
  let padding := if signed then bits[width - 1]?.getD (.enumeration 0) else .enumeration 0
  guard (extra.all (· == padding))
  return (.array (bits.take width).reverse, rest)

/-- READ on a logic vector accepts all nine symbols. In octal and hex,
X and Z each stand for a whole group. A separator must lie between digits.
The IEEE procedures read characters individually, so even a failed read
returns the suffix after the offending character. -/
def readLogic (name : String) (initial : Value) (text : String) (signed := false) : Option Value × String := Id.run do
  let size := groupSize name
  let width := match initial with | .array xs => xs.length | _ => 1
  let count := (width + size - 1) / size
  let mut rest := text.toList.dropWhile blank
  let mut bits := []
  for i in [:count] do
    if i > 0 && rest.head? == some '_' then rest := rest.drop 1
    let c :: tail := rest | return (none, "")
    rest := tail
    if size == 1 || c == 'Z' || c == 'X' then
      let some state := Logic.ofChar? c | return (none, String.ofList rest)
      bits := List.replicate size state ++ bits
    else
      let some digit := "0123456789ABCDEF".toList.idxOf? c.toUpper
        | return (none, String.ofList rest)
      if digit ≥ 2 ^ size then return (none, String.ofList rest)
      for j in [:size] do
        bits := (if digit.testBit (size - j - 1) then Logic.one else Logic.zero) :: bits
  let padding := bits.drop width
  if signed then
    let sign := bits[width - 1]?.getD .zero
    if padding.any (· != sign) then return (none, String.ofList rest)
  else if padding.contains .one then return (none, String.ofList rest)
  let result := (bits.take width).reverse.map fun state => Value.enumeration state.index
  let value := match initial with | .array _ => some (.array result) | _ => result.head?
  return (value, String.ofList rest)

/-- Parse one field. The third result is STRLEN for SREAD and unused for READ. -/
def parseField (name : String) (type : TypeId) (initial : Value) (text : String) :
    Option (Value × String × Nat) := do
  let raw := text.toList
  let input := raw.dropWhile blank
  if type == Builtin.character then
    return (.enumeration (← raw.head?).toNat, String.ofList (raw.drop 1), 0)
  let binary := type == Builtin.bitVector || Builtin.bitNumeric type
  if type == Builtin.string || binary then
    let .array items := initial | none
    if binary then
      if items.isEmpty then return (initial, text, 0)
      let (bits, rest) ← vector name items.length input (type == Builtin.bitSigned)
      return (bits, String.ofList rest, 0)
    if name == "sread" then
      let token := (input.take items.length).takeWhile (!blank ·)
      let chars := token.map fun c => Value.enumeration c.toNat
      return (.array (chars ++ items.drop chars.length), String.ofList (input.drop chars.length),
        chars.length)
    guard (raw.length ≥ items.length)
    return (characters (String.ofList (raw.take items.length)), String.ofList (raw.drop items.length), 0)
  if type == Builtin.bit then
    let c ← input.head?
    guard (c == '0' || c == '1')
    return (.enumeration (if c == '0' then 0 else 1), String.ofList (input.drop 1), 0)
  if type == Builtin.boolean then
    for word in ["true", "false"] do
      if (String.ofList (input.take word.length)).toLower == word then
        return (.enumeration (if word == "true" then 1 else 0), String.ofList (input.drop word.length), 0)
    return ← none
  let (n, rest) ← numericField input type
  return (.number n, String.ofList rest, 0)

/-- Render from the least significant end to zero-extend a partial leading digit. -/
private def vectorText (name : String) (bits : List Value) : String := Id.run do
  let size := groupSize name
  let mut result := []
  let mut pos := 0
  let mut digit := 0
  for bit in bits.reverse do
    if bit == .enumeration 1 then digit := digit + 2 ^ pos
    pos := pos + 1
    if pos == size then
      result := "0123456789ABCDEF".toList[digit]! :: result
      pos := 0
      digit := 0
  if pos > 0 then result := "0123456789ABCDEF".toList[digit]! :: result
  return String.ofList result

/-- Round once at the requested decimal place, retaining trailing zeros. -/
private def fixed (n : Rat) (places : Nat) : String :=
  let scale := 10 ^ places
  let scaled := (n.num.natAbs * scale + n.den / 2) / n.den
  let digits := toString (scaled % scale)
  let padding := String.ofList (List.replicate (places - digits.length) '0')
  (if n < 0 then "-" else "") ++ toString (scaled / scale) ++ "." ++ padding ++ digits

/-- DIGITS = 0 selects a normalized mantissa. Keep up to 17 significant
digits so decimal input at that precision survives a read and write.
Rounding can carry into the next exponent. -/
private def scientific (n : Rat) : String := Id.run do
  if n == 0 then return "0.0"
  let mut exp := Int.ofNat (toString n.num.natAbs).length - Int.ofNat (toString n.den).length
  let scale : Rat := 10 ^ exp.natAbs
  let mut mantissa := if exp < 0 then n * scale else n / scale
  if -1 < mantissa && mantissa < 1 then
    mantissa := mantissa * 10
    exp := exp - 1
  let mut text := fixed mantissa 16
  if text.startsWith "10." || text.startsWith "-10." then
    text := fixed (mantissa / 10) 16
    exp := exp + 1
  let trimmed := (text.dropEndWhile (· == '0')).toString
  let suffix := if exp == 0 then "" else "e" ++ toString exp
  return trimmed ++ (if trimmed.endsWith "." then "0" else "") ++ suffix

/-- Extract decimal TIME digits while the current place is an integral
number of femtoseconds. For minutes and hours this avoids emitting a
fraction such as `61/60`, which TEXTIO.READ cannot parse as a time. -/
private def timeText (fs : Int) (unit : TimeUnit) : String := Id.run do
  let mut scale := unit.scaleFs
  let mut rest := fs.natAbs % scale
  let mut text := (if fs < 0 then "-" else "") ++ toString (fs.natAbs / scale)
  if rest != 0 then
    text := text.push '.'
    for _ in [: (toString scale).length] do
      if rest == 0 || scale % 10 != 0 then break
      scale := scale / 10
      text := text ++ toString (rest / scale)
      rest := rest % scale
  return text ++ " " ++ unit.symbol

/-- Justification pads a short field and never truncates a long one. -/
def justify (text : String) (side width : Value) (limit : Nat) (origin : Origin) :
    Result String := do
  let .number n := width | errorAt origin .typeMismatch "expected TEXTIO width"
  if n < 0 || n > limit || text.length > limit then
    errorAt origin .invalidLiteral "TEXTIO line length limit exceeded"
  let padding := String.ofList (List.replicate (n.num.toNat - text.length) ' ')
  return if side == .enumeration 0 then padding ++ text else text ++ padding

/-- Format the selected WRITE overload before applying its common FIELD argument. -/
def formatField (name : String) (type : TypeId) (value : Value) (extra : List Value)
    (limit : Nat) (origin : Origin) : Result String := do
  if type == Builtin.logic || Builtin.logicArray type then
    let op := match name with
      | "hwrite" => "to_hstring"
      | "owrite" => "to_ostring"
      | _ => "to_string"
    let some chars := Numeric.logicOperation op (type == Builtin.signed) Builtin.string [value]
      | errorAt origin .typeMismatch "invalid logic field"
    return ← lineText chars origin
  match value with
  | .enumeration n =>
    if type == Builtin.boolean then return if n == 0 then "false" else "true"
    if type == Builtin.bit then return toString n
    if type == Builtin.character then return String.singleton (Char.ofNat n)
  | .array bits =>
    if type == Builtin.bitVector || Builtin.bitNumeric type then
      let size := groupSize name
      let count := (size - bits.length % size) % size
      let sign := if type == Builtin.bitSigned then bits.head?.getD (.enumeration 0) else .enumeration 0
      return vectorText name (List.replicate count sign ++ bits)
    if type == Builtin.string then return ← lineText value origin
  | .number n =>
    if type == Builtin.integer then return toString n.num
    if let [.number arg] := extra then
      if type == Builtin.real then
        if arg < 0 || arg > limit then errorAt origin .invalidLiteral "TEXTIO DIGITS exceeds limit"
        return if arg == 0 then scientific n else fixed n arg.num.toNat
      if type == Builtin.time then
        let some unit := TimeUnit.all.find? (fun u => arg == u.scaleFs)
          | errorAt origin .invalidLiteral "expected a standard TIME unit"
        return timeText n.num unit
  | _ => pure ()
  errorAt origin .unsupported "unsupported TEXTIO field type"

end LeanVHDL.Simulation.TextIO
