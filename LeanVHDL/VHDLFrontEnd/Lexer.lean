/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.CST

/-!
# VHDL tokens and source positions

The lexer splits VHDL source into identifiers, keywords, literals and delimiters. It
attaches whitespace and comments to the following token and records each token's UTF-8 byte
range.

`Diagnostic.format` converts an error offset into a line and column for the reader.
-/

namespace LeanVHDL.VHDLFrontEnd
open CST

structure Diagnostic where
  offset : Nat
  message : String
  deriving Repr, BEq, Inhabited

def Diagnostic.format (source : String) (d : Diagnostic) : String := Id.run do
  let mut line := 1
  let mut column := 1
  let mut byte := 0
  for c in source.toList do
    if byte ≥ d.offset then break
    byte := byte + c.utf8Size
    if c == '\n' then
      line := line + 1
      column := 1
    else column := column + 1
  return s!"{line}:{column}: {d.message}"

private def keywords : List String :=
  ("abs access after alias all and architecture array assert assume " ++
   "assume_guarantee attribute begin block body buffer bus case component " ++
   "configuration constant context cover default disconnect downto else elsif " ++
   "end entity exit fair file for force function generate generic group guarded " ++
   "if impure in inertial inout is label library linkage literal loop map mod " ++
   "nand new next nor not null of on open or others out package parameter port " ++
   "postponed procedure process property protected pure range record register " ++
   "reject release rem report restrict restrict_guarantee return rol ror select " ++
   "sequence severity shared signal sla sll sra srl strong subtype then to " ++
   "transport type unaffected units until use variable vmode vprop vunit wait " ++
   "when while with xnor xor").splitOn " "

private def letter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
  (192 ≤ c.toNat && c.toNat ≤ 255 && c.toNat != 215 && c.toNat != 247)

/-- ISO 8859-1 graphic characters include space and nonbreaking space. -/
private def graphic (c : Char) : Bool :=
  (32 ≤ c.toNat && c.toNat ≤ 126) || (160 ≤ c.toNat && c.toNat ≤ 255)

/-- A format effector other than horizontal tab ends a VHDL line. -/
private def lineEnd (c : Char) : Bool := 10 ≤ c.toNat && c.toNat ≤ 13

private def wordChar (c : Char) : Bool := letter c || c.isDigit || c == '_'

private def bitBase (s : String) : Bool :=
  ["b", "o", "x", "d", "ub", "uo", "ux", "sb", "so", "sx"].contains s.toLower

private structure LexState where
  rest : List Char
  offset : Nat := 0

private abbrev L := StateT LexState (Except Diagnostic)

private def failLex (message : String) : L α := do
  throw ({ offset := (← get).offset, message } : Diagnostic)

private def peek : L (Option Char) := return (← get).rest.head?

private def pop : L Char := do
  let s ← get
  match s.rest with
  | [] => failLex "unexpected end of source"
  | c :: cs =>
    set ({ rest := cs, offset := s.offset + c.utf8Size } : LexState)
    return c

private def takeWhile (p : Char → Bool) : L String := do
  let mut cs := #[]
  while (← peek).any p do cs := cs.push (← pop)
  return String.ofList cs.toList

/-- Consume a doubled-escape string or extended identifier, including delimiters. -/
private partial def quoted (delimiter : Char) : L String := do
  let mut result := String.singleton (← pop)
  repeat
    let c ← pop
    if lineEnd c then failLex "newline inside a quoted token"
    if !graphic c then failLex "expected a graphic character"
    result := result.push c
    if c == delimiter then
      if (← peek) == some delimiter then
        result := result.push (← pop)
      else
        if delimiter == '\\' && result.length == 2 then failLex "empty extended identifier"
        return result
  unreachable!

/-- Preserve implementation-specific tool directives with leading trivia.
Protected input requires a processing service. Never discard an envelope
marker and then treat its contents as ordinary design text. -/
private def directive : L String := do
  let start := (← get).offset
  let tick ← pop
  let space ← takeWhile (fun c => c == ' ' || c.toNat == 160 || c == '\t')
  let name ← if (← peek) == some '\\' then quoted '\\' else takeWhile wordChar
  if name.isEmpty || name.front.isDigit || name.startsWith "_" || name.endsWith "_" ||
      name.contains "__" || keywords.contains name.toLower then
    failLex "expected a tool directive identifier"
  if name.toLower == "protect" then
    throw ({offset := start, message := "PROTECT envelope processing is unavailable"} : Diagnostic)
  let rest ← takeWhile (fun c => !lineEnd c)
  unless rest.toList.all graphic do failLex "expected graphic characters in a tool directive"
  return String.singleton tick ++ space ++ name ++ rest

private partial def trivia : L String := do
  let ws ← takeWhile fun c => c.isWhitespace || lineEnd c || c.toNat == 160
  match (← get).rest with
  | '`' :: _ => return ws ++ (← directive) ++ (← trivia)
  | '-' :: '-' :: _ =>
    let comment ← takeWhile (fun c => !lineEnd c)
    return ws ++ comment ++ (← trivia)
  | '/' :: '*' :: _ =>
    let mut comment := (String.singleton (← pop)).push (← pop)
    repeat
      match (← get).rest with
      | [] => failLex "unterminated delimited comment"
      | '*' :: '/' :: _ =>
        comment := (comment.push (← pop)).push (← pop)
        break
      | _ => comment := comment.push (← pop)
    return ws ++ comment ++ (← trivia)
  | _ => return ws

private def exponent : L String := do
  if (← peek).any (fun c => c == 'e' || c == 'E') then
    let mut result := String.singleton (← pop)
    if (← peek).any (fun c => c == '+' || c == '-') then
      result := result.push (← pop)
    let digits ← takeWhile (fun c => c.isDigit || c == '_')
    if digits.isEmpty then failLex "expected exponent digits"
    return result ++ digits
  return ""

private def number : L String := do
  let mut result ← takeWhile (fun c => c.isDigit || c == '_')
  if (← peek) == some '#' then
    result := result.push (← pop)
    let digits ← takeWhile (fun c => c.isDigit || letter c || c == '_' || c == '.')
    if digits.isEmpty then failLex "expected based-literal digits"
    result := result ++ digits
    if (← peek) != some '#' then failLex "expected closing '#' in based literal"
    result := result.push (← pop)
  else
    match (← get).rest with
    | '.' :: c :: _ =>
      if c.isDigit then
        result := result.push (← pop)
        result := result ++ (← takeWhile (fun c => c.isDigit || c == '_'))
    | _ => pure ()
  return result ++ (← exponent)

/-- The separators in a bit string cannot be adjacent or appear at either end. -/
private def bitDigits : L String := do
  let text ← quoted '"'
  if text.startsWith "\"_" || text.endsWith "_\"" || text.contains "__" then
    failLex "expected a single underscore between bit string digits"
  return text

/-- A type mark before the apostrophe in `bit'('1')` distinguishes qualification
from the standalone character literal for an opening parenthesis. -/
private def nextToken (previous : Option Token) (leading : String) : L Token := do
  let start := (← get).offset
  let (kind, text) ← match (← get).rest with
    | [] => pure (.eof, "")
    | '\\' :: _ => do pure (.extendedIdentifier, ← quoted '\\')
    | '"' :: _ => do pure (.string, ← quoted '"')
    | '\'' :: c :: '\'' :: _ => do
      if c == '(' && previous.any (fun t =>
          t.kind == .identifier || t.kind == .extendedIdentifier || t.text == ")") then
        pure (.delimiter, String.singleton (← pop))
      else
        if !graphic c then failLex "invalid character literal"
        let a ← pop
        let b ← pop
        let d ← pop
        pure (.character, String.ofList [a, b, d])
    | c :: _ => do
      if letter c then
        let word ← takeWhile wordChar
        if word.endsWith "_" || (word.splitOn "__").length > 1 then
          failLex "basic identifiers cannot end with '_' or contain '__'"
        if bitBase word && (← peek) == some '"' then
          pure (.bitString, word ++ (← bitDigits))
        else pure (if keywords.contains word.toLower then .keyword else .identifier, word)
      else if c.isDigit then
        let n ← number
        let s ← get
        let base ← takeWhile letter
        if bitBase base && (← peek) == some '"' then
          pure (.bitString, n ++ base ++ (← bitDigits))
        else
          set s
          pure (.numeric, n)
      else
        let mut matched := ""
        for symbol in ["?/=", "?<=", "?>=", "=>", "**", ":=", "/=", ">=", "<=",
            "<>", "<<", ">>", "?=", "?<", "?>", "??"] do
          if symbol.toList.isPrefixOf (← get).rest then
            matched := symbol
            break
        if !matched.isEmpty then
          for _ in matched.toList do discard pop
          pure (.delimiter, matched)
        else if "&'()*+,-./:;<=>|[]?@^".contains c then
          pure (.delimiter, String.singleton (← pop))
        else failLex s!"unexpected character '{c}'"
  return { kind, text, leading, span := { start, stop := (← get).offset } }

/-- §15.3 requires a separator between adjacent identifiers and abstract literals.
The length and base of a bit string already form a single token. -/
private def needsSeparator (token : Token) : Bool :=
  token.kind == .identifier || token.kind == .extendedIdentifier || token.kind == .numeric

/-- Lossless lexing. The final EOF token owns trailing comments and whitespace. -/
def lex (source : String) : Except Diagnostic (Array Token) := do
  let action : L (Array Token) := do
    let mut tokens := #[]
    repeat
      let t ← nextToken tokens.back? (← trivia)
      if t.leading.isEmpty && needsSeparator t && tokens.back?.any needsSeparator then
        throw ({offset := t.span.start, message := "expected a separator between adjacent names or numbers"} : Diagnostic)
      tokens := tokens.push t
      if t.kind == .eof then return tokens
    unreachable!
  return (← action.run { rest := source.toList }).1

end LeanVHDL.VHDLFrontEnd
