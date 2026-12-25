/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.VHDLFrontEnd.Protect.Encoding

/-!
# Protected regions within a VHDL source file

An author marks plaintext with BEGIN and END. A recipient instead sees
BEGIN_PROTECTED, metadata and encoded binary blocks. This module checks
their order and boundaries before a key provider can receive any data.
The encoded text is never tokenized as VHDL.
-/

namespace LeanVHDL.VHDLFrontEnd.Protect

/-- An encrypted block with the directives that identify its key and methods. -/
structure Block where
  /-- Method and key fields through the encoding directive in source order. -/
  fields : List Field
  /-- Ciphertext including the initialization vector where applicable. -/
  bytes : ByteArray
  deriving Inhabited

/-- A validated decryption envelope. Policy metadata travels with the blocks. -/
structure Envelope where
  /-- Author, licensing, producing tool, viewport and comment directives. -/
  header : List Field
  /-- Alternative encrypted copies of a session key in recipient order. -/
  keys : Array Block
  /-- Encrypted VHDL source. -/
  data : Block
  /-- Optional encrypted signature. Verification is mandatory when present. -/
  digest : Option Block
  deriving Inhabited

/-- Public source positions of encrypted input. -/
structure Region where
  /-- From the opening grave accent through the final directive line. -/
  span : CST.Span
  /-- Metadata and encoded blocks after validation and transport decoding. -/
  envelope : Envelope

/-- A source interval submitted for encryption by the author. -/
structure Request where
  /-- Complete envelope, including its initial specification and END. -/
  span : CST.Span
  /-- Only the source text following the BEGIN line. -/
  body : CST.Span
  /-- Instructions and comments in source order. -/
  fields : List Field
  /-- Comment directives inside the body must stay outside the ciphertext. -/
  comments : Array CST.Span

/-- All format effectors except horizontal tab terminate a VHDL line. -/
def lineEnd (c : Char) : Bool := 10 ≤ c.toNat && c.toNat ≤ 13

/-- Count a CRLF pair as one line boundary but retain both source bytes. -/
def ending (chars : List Char) : Nat :=
  match chars with
  | '\r' :: '\n' :: _ | '\n' :: '\r' :: _ => 2
  | c :: _ => if lineEnd c then 1 else 0
  | [] => 0

/-- The portion of the decryption envelope still to be classified. -/
private structure Reader where
  /-- Directives since the previous encrypted block. -/
  pending : Array Field := #[]
  /-- Public envelope metadata and comments. -/
  header : Array Field := #[]
  /-- Completed key blocks. -/
  keys : Array Block := #[]
  /-- Completed data block. -/
  data : Option Block := none
  /-- Completed signature. -/
  digest : Option Block := none
  /-- Encoded payload of the block currently being read. -/
  lines : Array String := #[]
  /-- The block marker that switched the reader into payload mode. -/
  marker : Option String := none

/-- Check the optional pairs at the start of an envelope and the required
agent. Each pair permits either order, but the groups have a fixed order. -/
private def checkMetadata (fields : Array Field) : Except String Unit := do
  let mut last := 0
  let mut seen := []
  let mut views : List (String × String) := []
  for f in fields do
    if f.key == "comment" then continue
    let rank ← match f.key with
      | "author" | "author_info" => pure 1
      | "decrypt_license" | "runtime_license" => pure 2
      | "encrypt_agent" | "encrypt_agent_info" => pure 3
      | "viewport" => pure 4
      | _ => throw "invalid PROTECT metadata"
    if rank < last || (rank != 4 && seen.contains f.key) then
      throw "duplicate or misplaced PROTECT metadata"
    if rank == 4 then
      let name := (f.args.lookup "object").getD ""
      let obj := if name.contains '\\' then name else name.toLower
      let access := ((f.args.lookup "access").getD "").toUpper
      if (views.lookup obj).any (· != access) then throw "conflicting PROTECT viewports"
      views := (obj, access) :: views
    last := rank
    seen := f.key :: seen
  unless seen.contains "encrypt_agent" do throw "missing PROTECT encrypt_agent"

/-- The first block separates metadata from key or data fields. -/
private def beginBlock (r : Reader) (key : String) : Except String Reader := do
  let mut state := r
  if r.keys.isEmpty && r.data.isNone then
    let i := r.pending.findIdx fun f => f.key.startsWith "key_" || f.key.startsWith "data_"
    let header := r.header ++ r.pending.extract 0 i
    checkMetadata header
    state := {r with header, pending := r.pending.extract i r.pending.size}
  let names := state.pending.toList.map (·.key)
  let valid := match key with
    | "key_block" => r.data.isNone &&
      [ ["key_keyowner", "key_method", "encoding"],
        ["key_keyowner", "key_keyname", "key_method", "encoding"] ].contains names
    | "data_block" => r.data.isNone && (if r.keys.isEmpty then
      [ ["data_keyowner", "data_method", "encoding"],
        ["data_keyowner", "data_keyname", "data_method", "encoding"] ].contains names
      else names == ["data_method", "encoding"])
    | _ => r.data.isSome && r.digest.isNone &&
      [ ["digest_keyowner", "digest_key_method", "digest_method", "encoding"],
        ["digest_keyowner", "digest_keyname", "digest_key_method", "digest_method",
          "encoding"] ].contains names
  unless valid do throw "invalid PROTECT block order or fields"
  return {state with marker := some key}

/-- Finish exactly one block before processing the next directive. -/
private def finishBlock (r : Reader) : Except String Reader := do
  let some marker := r.marker | return r
  let some spec := r.pending.back? | throw "missing PROTECT encoding"
  let some size := (spec.args.lookup "bytes").bind String.toNat?
    | throw "missing PROTECT byte count"
  if size == 0 then throw "empty PROTECT block"
  let bytes ← (← Encoding.ofField spec).decode r.lines size
  let block : Block := {fields := r.pending.toList, bytes}
  let next := {r with pending := #[], marker := none, lines := #[]}
  match marker with
  | "key_block" => return {next with keys := r.keys.push block}
  | "data_block" => return {next with data := some block}
  | _ => return {next with digest := some block}

/-- Read combined keyword expressions, allowing comments between specifications. -/
private def consume (r : Reader) (fields : List Field) : Except String (Reader × Bool) := do
  let mut state := r
  let mut done := false
  for f in fields do
    if done || state.marker.isSome then throw "unexpected PROTECT keyword after a block marker"
    match f.key with
    | "key_block" | "data_block" | "digest_block" => state ← beginBlock state f.key
    | "comment" => state := {state with header := state.header.push f}
    | "end_protected" => done := true
    | _ => state := {state with pending := state.pending.push f}
  return (state, done)

/-- Detect directives only at line boundaries. A grave accent may itself
be a uuencode digit, so the complete keyword must match. -/
private def instruction? (line : String) : Option String := do
  let text ← line.trimAscii.dropPrefix? "`"
  let text := text.trimAsciiStart
  guard ((text.take 7).toString.toLower == "protect")
  let rest := text.drop 7
  guard (rest.isEmpty || rest.front.isWhitespace || rest.front.toNat == 160)
  return rest.toString

/-- Read through END_PROTECTED, returning the original spelling up to the
last directive and the untouched remainder for the surrounding lexer. -/
def readEnvelope (first : List Field) (source : List Char) :
    Except String (Envelope × String × List Char) := do
  let (initial, done) ← consume {} first
  if done then throw "empty PROTECT envelope"
  let mut state := initial
  let mut rest := source
  let mut text := ""
  repeat
    let n := ending rest
    if n == 0 then throw "unterminated PROTECT envelope"
    let line := (rest.drop n).takeWhile (!lineEnd ·)
    text := text ++ String.ofList (rest.take n) ++ String.ofList line
    rest := rest.drop (n + line.length)
    let line := String.ofList line
    if let some args := instruction? line then
      let (updated, complete) ← consume (← finishBlock state) (← parseFields args)
      state := updated
      if complete then
        let some data := state.data | throw "missing PROTECT data block"
        unless state.pending.isEmpty do throw "unfinished PROTECT specification"
        return ({header := state.header.toList, keys := state.keys, data, digest := state.digest},
          text, rest)
    else if state.marker.isSome then state := {state with lines := state.lines.push line}
    else if !line.trimAscii.isEmpty then throw "unexpected text in PROTECT envelope"
  unreachable!

end LeanVHDL.VHDLFrontEnd.Protect
