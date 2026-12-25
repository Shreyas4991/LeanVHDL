/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Protect.Envelope

/-!
# VHDL tokens and source positions

The lexer splits VHDL source into identifiers, keywords, literals and delimiters. It
attaches whitespace and comments to the following token and records each token's UTF-8 byte
range.

`Diagnostic.format` converts an error offset into a line and column for the reader.
-/

namespace LeanVHDL.VHDLFrontEnd
open CST

/-- A lexical or syntax error anchored to the original source. -/
structure Diagnostic where
  /-- Zero-based UTF-8 byte position of the error. -/
  offset : Nat
  /-- Human-readable description without the line and column. -/
  message : String
  deriving Repr, BEq, Inhabited

/-- Render one-based line and character coordinates, treating CRLF as one boundary. -/
def Diagnostic.format (source : String) (d : Diagnostic) : String := Id.run do
  let mut line := 1
  let mut column := 1
  let mut byte := 0
  let mut previous := 0
  for c in source.toList do
    if byte ≥ d.offset then break
    byte := byte + c.utf8Size
    if Protect.lineEnd c then
      if (previous == 13 && c.toNat == 10) || (previous == 10 && c.toNat == 13) then
        previous := 0
      else
        line := line + 1
        previous := c.toNat
      column := 1
    else
      previous := 0
      column := column + 1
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
private abbrev lineEnd := Protect.lineEnd

private def wordChar (c : Char) : Bool := letter c || c.isDigit || c == '_'

private def bitBase (s : String) : Bool :=
  ["b", "o", "x", "d", "ub", "uo", "ux", "sb", "so", "sx"].contains s.toLower

/-- A tool instruction with its original spelling and source interval. -/
structure ToolDirective where
  /-- Identifier as written, including delimiters for extended names. -/
  name : String
  /-- Graphic characters after the identifier, excluding the line ending. -/
  arguments : String
  /-- From the grave accent up to the end of the instruction. -/
  span : Span
  deriving Repr, BEq

/-- Directives identified outside strings, character literals and comments. -/
structure Directives where
  /-- Vendor instructions are retained without executing external code. -/
  vendor : Array ToolDirective := #[]
  /-- Source regions that the author designated for encryption. -/
  requests : Array Protect.Request := #[]
  /-- Validated ciphertext available only to the protected-input driver. -/
  protectedRegions : Array Protect.Region := #[]
  /-- Policy statements found in a decrypted fragment, with their original extent. -/
  policy : Array (Span × List Protect.Field) := #[]

/-- An author's specification followed by the text between BEGIN and END. -/
private structure AuthorRegion where
  /-- Position of the first specification in this envelope. -/
  start : Nat
  /-- First source byte after BEGIN, once the marker has been read. -/
  body : Option Nat := none
  /-- Header expressions, including comment directives from the body. -/
  fields : Array Protect.Field := #[]
  /-- Original comment locations for exclusion from encrypted source text. -/
  comments : Array Span := #[]

/-- Current input position and the directive state at that boundary. -/
private structure LexState where
  /-- Unconsumed characters. -/
  rest : List Char
  /-- UTF-8 byte position of the next character. -/
  offset : Nat := 0
  /-- Only a private scan for protected regions may consume ciphertext. -/
  scanProtected : Bool := false
  /-- License and viewport directives may be inside the encrypted text. -/
  decrypted : Bool := false
  /-- Instructions and complete envelopes seen so far. -/
  directives : Directives := {}
  /-- An author envelope spanning multiple source lines. -/
  author : Option AuthorRegion := none

private abbrev L := StateT LexState (Except Diagnostic)

private def failLex (message : String) : L α := do
  throw ({ offset := (← get).offset, message } : Diagnostic)

private def peek : L (Option Char) := return (← get).rest.head?

private def pop : L Char := do
  let s ← get
  match s.rest with
  | [] => failLex "unexpected end of source"
  | c :: cs =>
    set {s with rest := cs, offset := s.offset + c.utf8Size}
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

/-- Attach protection errors to the directive, without quoting payload data. -/
private def atDirective (start : Nat) (action : Except String α) : L α := do
  match action with
  | .ok value => return value
  | .error message => throw ({offset := start, message} : Diagnostic)

/-- Record a plaintext region without changing the source used by the author. -/
private def authorDirective (span : Span) (fields : List Protect.Field) : L Unit := do
  let s ← get
  let region := s.author.getD {start := span.start}
  if let some start := region.body then
    if fields.map (·.key) == ["end"] then
      let request : Protect.Request := {
        span := {start := region.start, stop := span.stop}, body := {start, stop := span.start}
        fields := region.fields.toList, comments := region.comments}
      set {s with author := none, directives.requests := s.directives.requests.push request}
    else if fields.all (·.key == "comment") then
      let next := {region with
        fields := region.fields ++ fields.toArray, comments := region.comments.push span}
      set {s with author := some next}
    -- Only the first END delimits the body. Other instructions remain source text.
    else pure ()
    return
  let beginText := fields.getLast?.any (·.key == "begin")
  let header := if beginText then fields.dropLast else fields
  let accumulated := region.fields ++ header.toArray
  if beginText then atDirective span.start (Protect.checkHeader accumulated.toList)
  let body := if beginText then some (span.stop + Protect.ending s.rest) else none
  set {s with author := some {region with fields := accumulated, body}}

/-- Keep encrypted blocks outside the regular VHDL token stream. -/
private def protection (span : Span) (args : String) : L String := do
  let fields ← atDirective span.start (Protect.parseFields args)
  if (← get).decrypted && fields.all (fun f =>
      ["decrypt_license", "runtime_license", "viewport", "comment"].contains f.key) then
    modify fun s => {s with directives.policy := s.directives.policy.push (span, fields)}
    return ""
  unless fields.head?.any (·.key == "begin_protected") do
    authorDirective span fields
    return ""
  let s ← get
  unless s.scanProtected do
    throw ({offset := span.start, message := "PROTECT requires an authorized decryption provider"} : Diagnostic)
  if s.author.any (·.body.isNone) then failLex "unexpected PROTECT envelope in an encryption header"
  let (envelope, text, rest) ← atDirective span.start (Protect.readEnvelope fields.tail s.rest)
  let offset := span.stop + text.utf8ByteSize
  let region : Protect.Region := {span := {span with stop := offset}, envelope}
  -- A recipient envelope inside author text belongs to the text being encrypted.
  let nested := s.author.isSome
  let regions := if nested then s.directives.protectedRegions else s.directives.protectedRegions.push region
  set {s with rest, offset, directives.protectedRegions := regions}
  return text

/-- Vendor directives take effect as preserved trivia at any token boundary.
Extended names are case-sensitive and distinct from the basic name PROTECT. -/
private def directive : L String := do
  let start := (← get).offset
  let tick ← pop
  let space ← takeWhile (fun c => c == ' ' || c.toNat == 160 || c == '\t')
  let extended := (← peek) == some '\\'
  let name ← if extended then quoted '\\' else takeWhile wordChar
  unless extended || (name.toList.head?.any letter && !name.endsWith "_" &&
      !name.contains "__" && !keywords.contains name.toLower) do
    failLex "expected a tool directive identifier"
  let arguments ← takeWhile (fun c => !lineEnd c)
  unless arguments.toList.all graphic do failLex "expected graphic characters in a tool directive"
  let span : Span := {start, stop := (← get).offset}
  let text := String.singleton tick ++ space ++ name ++ arguments
  if name.toLower == "protect" then return text ++ (← protection span arguments)
  modify fun s => {s with directives.vendor := s.directives.vendor.push {name, arguments, span}}
  return text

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

/-- A protected scan exposes metadata only. Ordinary lexing must reject ciphertext. -/
private def scan (source : String) (scanProtected : Bool) (decrypted := false) :
    Except Diagnostic (Array Token × Directives) := do
  let action : L (Array Token) := do
    let mut tokens := #[]
    repeat
      let t ← nextToken tokens.back? (← trivia)
      if let some region := (← get).author then
        if region.body.isNone || t.kind == .eof then
          throw ({offset := region.start, message := "incomplete PROTECT encryption envelope"} : Diagnostic)
      if t.leading.isEmpty && needsSeparator t && tokens.back?.any needsSeparator then
        throw ({offset := t.span.start, message := "expected a separator between adjacent names or numbers"} : Diagnostic)
      tokens := tokens.push t
      if t.kind == .eof then return tokens
    unreachable!
  let (tokens, state) ← action.run {rest := source.toList, scanProtected, decrypted}
  return (tokens, state.directives)

/-- Lossless lexing. The final EOF token owns trailing comments and whitespace. -/
def lex (source : String) : Except Diagnostic (Array Token) :=
  (scan source false).map Prod.fst

/-- Inspect tool instructions and protected regions without producing a design
that silently omits protected logic. -/
def scanDirectives (source : String) : Except Diagnostic Directives :=
  (scan source true).map Prod.snd

/-- Identify licenses and nested envelopes in source returned by a trusted
provider. The caller must enforce every policy before analysis. -/
def scanDecrypted (source : String) : Except Diagnostic Directives :=
  (scan source true true).map Prod.snd

end LeanVHDL.VHDLFrontEnd
