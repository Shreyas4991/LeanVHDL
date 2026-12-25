/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.VHDLFrontEnd.CST

/-!
# VHDL source protection directives

A PROTECT line can carry several ordered instructions. The parser reads
quoted values and named arguments without splitting at commas inside strings.
It checks the forms of individual instructions before envelope processing.
-/

namespace LeanVHDL.VHDLFrontEnd.Protect

/-- One keyword expression. The position of a field in a group is significant. -/
structure Field where
  /-- Case-insensitive directive keyword in lower case. -/
  key : String
  /-- Decoded string value for a simple assignment. -/
  value : String := ""
  /-- Parameters for encoding, licensing or a viewport, in source order. -/
  args : List (String × String) := []
  deriving Repr, BEq, Inhabited

/-- Parse one directive line, excluding its line terminator. -/
private abbrev ReadLine := StateT (List Char) (Except String)

/-- Skip spaces between lexical elements within a directive. -/
private def spaces : ReadLine Unit :=
  modify (·.dropWhile fun c => c == ' ' || c.toNat == 160)

/-- Match punctuation outside a quoted literal. -/
private def accept (c : Char) : ReadLine Bool := do
  spaces
  let next :: rest ← get | return false
  if next != c then return false
  set rest
  return true

/-- Require a delimiter between keyword expressions. -/
private def requireChar (c : Char) : ReadLine Unit := do
  unless ← accept c do throw s!"expected '{c}' in PROTECT directive"

/-- Consume a nonempty run of characters of the specified class. -/
private def word (p : Char → Bool) : ReadLine String := do
  spaces
  let chars ← get
  let token := chars.takeWhile p
  if token.isEmpty then throw "missing PROTECT keyword or literal"
  set (chars.drop token.length)
  return String.ofList token

/-- All standard PROTECT keywords have basic identifier spelling. -/
private def keyword : ReadLine String := do
  return (← word fun c => c.isAlphanum || c == '_').toLower

/-- A doubled quote denotes a single quote inside a VHDL string. -/
private def literal : ReadLine String := do
  requireChar '"'
  let mut result := ""
  repeat
    let c :: rest ← get | throw "unterminated PROTECT string"
    set rest
    if c == '"' then
      if rest.head? != some '"' then return result
      set rest.tail
    result := result.push c
  unreachable!

/-- Integers use decimal digits with optional single separators. -/
private def number : ReadLine String := do
  let digits ← word fun c => c.isDigit || c == '_'
  if digits.startsWith "_" || digits.endsWith "_" || digits.contains "__" then
    throw "invalid integer in PROTECT directive"
  return digits.replace "_" ""

/-- Read a nonempty parameter list. Only byte counts, lengths and license
match values have integer syntax. -/
private def arguments : ReadLine (List (String × String)) := do
  requireChar '('
  let mut fields := []
  repeat
    let key ← keyword
    requireChar '='
    let value ← if ["line_length", "bytes", "match"].contains key then number else literal
    fields := (key, value) :: fields
    if !(← accept ',') then break
  requireChar ')'
  return fields.reverse

/-- Parameter names and ordering are part of the individual productions
in §24.1.2. A license request is data and never names a library to load here. -/
private def checkArguments (field : Field) : Except String Unit := do
  let names := field.args.map Prod.fst
  match field.key with
  | "encoding" =>
    unless [["enctype"], ["enctype", "bytes"], ["enctype", "line_length"],
        ["enctype", "line_length", "bytes"]].contains names do
      throw "invalid PROTECT encoding parameters"
    unless ["base64", "uuencode"].contains ((field.args.lookup "enctype").getD "") do
      throw "unsupported PROTECT encoding"
  | "viewport" =>
    unless names == ["object", "access"] &&
        ["R", "W", "RW"].contains ((field.args.lookup "access").getD "").toUpper do
      throw "invalid PROTECT viewport"
  | _ =>
    unless names == ["library", "entry", "feature", "match"] ||
        names == ["library", "entry", "feature", "exit", "match"] do
      throw "invalid PROTECT license parameters"

/-- Read one instruction, including the complete value if one is required. -/
private def field : ReadLine Field := do
  let key ← keyword
  if ["begin", "end", "begin_protected", "end_protected", "key_block",
      "data_block", "digest_block"].contains key then return {key}
  requireChar '='
  if ["encoding", "viewport", "runtime_license", "decrypt_license"].contains key then
    let result : Field := {key, args := ← arguments}
    checkArguments result
    return result
  unless ["author", "author_info", "encrypt_agent", "encrypt_agent_info", "key_keyowner",
      "key_keyname", "key_method", "data_keyowner", "data_keyname", "data_method",
      "digest_keyowner", "digest_keyname", "digest_key_method", "digest_method",
      "comment"].contains key do throw "unknown PROTECT keyword"
  return {key, value := ← literal}

/-- Expand comma-separated expressions in the order written (§24.1.1). -/
def parseFields (text : String) : Except String (List Field) := do
  let action : ReadLine (List Field) := do
    let mut fields := [← field]
    while ← accept ',' do fields := (← field) :: fields
    unless (← get).isEmpty do throw "unexpected text in PROTECT directive"
    return fields.reverse
  return (← action.run text.toList).1

/-- Validate metadata on the author's plaintext side of an envelope. -/
def checkHeader (fields : List Field) : Except String Unit := do
  let mut seen : List String := []
  let mut hasKey := false
  for f in fields do
    if ["viewport", "comment"].contains f.key then continue
    if ["begin", "end", "begin_protected", "end_protected", "encrypt_agent",
        "encrypt_agent_info", "data_block"].contains f.key then
      throw "unexpected PROTECT keyword in encryption header"
    if f.key == "key_block" then
      if seen.any (·.startsWith "key_") &&
          !(seen.contains "key_keyowner" && seen.contains "key_method") then
        throw "incomplete PROTECT key specification"
      seen := seen.filter (!·.startsWith "key_")
      hasKey := true
      continue
    if seen.contains f.key then throw "duplicate PROTECT keyword"
    seen := f.key :: seen
  if seen.any (·.startsWith "key_") then throw "missing PROTECT key_block"
  if hasKey && (seen.contains "data_keyowner" || seen.contains "data_keyname") then
    throw "a session key excludes a PROTECT data key owner"
  if !hasKey && seen.any (·.startsWith "data_") &&
      !(seen.contains "data_keyowner" && seen.contains "data_method") then
    throw "incomplete PROTECT data specification"
  if seen.any (·.startsWith "digest_") && !seen.contains "digest_block" then
    throw "missing PROTECT digest_block"
  if seen.contains "digest_keyowner" != seen.contains "digest_key_method" ||
      (seen.contains "digest_keyname" && !seen.contains "digest_keyowner") then
    throw "incomplete PROTECT digest specification"

end LeanVHDL.VHDLFrontEnd.Protect
