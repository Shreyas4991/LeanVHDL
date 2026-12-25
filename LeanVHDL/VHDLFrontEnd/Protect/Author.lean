/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.VHDLFrontEnd.Lexer

/-!
# Preparing VHDL for exchange with a recipient

Authors can mark plaintext in a design with PROTECT directives and supply
a trusted encryption service. LeanVHDL handles the VHDL boundaries, metadata
and transport encoding. The service owns key selection, cryptographic
operations, signing and generation of fresh initialization vectors.
-/

namespace LeanVHDL.VHDLFrontEnd.Protect

/-- A trusted service receives the author's specifications and exact source
octets. It must enforce all requested methods and key identities. Return none
when any requested operation cannot be performed. -/
abbrev Encrypt := List Field → ByteArray → IO (Option Envelope)

/-- Copy a half-open interval with known UTF-8 boundaries. -/
def sourceSlice (source : String) (start stop : Nat) : String :=
  String.Pos.Raw.extract source ⟨start⟩ ⟨stop⟩

/-- Exclude comment directives but retain their surrounding source bytes. -/
private def plaintext (source : String) (request : Request) : ByteArray := Id.run do
  let mut start := request.body.start
  let mut text := ""
  for comment in request.comments do
    text := text ++ sourceSlice source start comment.start
    start := comment.stop
  return (text ++ sourceSlice source start request.body.stop).toUTF8

/-- Double internal quotes as required for a VHDL string literal. -/
private def quoted (s : String) : String :=
  "\"" ++ s.replace "\"" "\"\"" ++ "\""

/-- Write one metadata assignment. Numeric fields have unquoted values. -/
private def renderField (field : Field) : String :=
  let parts := field.args.map fun (name, value) =>
    name ++ "=" ++ (if ["match", "line_length", "bytes"].contains name then value else quoted value)
  let value := if parts.isEmpty then quoted field.value else "(" ++ String.intercalate "," parts ++ ")"
  "`protect " ++ field.key ++ "=" ++ value ++ "\n"

/-- Use the requested transport encoding for every encrypted block. -/
private def renderBlock (enc : Encoding) (marker : String) (block : Block) : String := Id.run do
  let name := if enc == .base64 then "base64" else "uuencode"
  let spec : Field := {key := "encoding", args := [("enctype", name), ("bytes", toString block.bytes.size)]}
  let attrs := block.fields.filter (·.key != "encoding")
  return String.join (attrs.map renderField) ++ renderField spec ++ "`protect " ++ marker ++ "\n" ++
    String.join ((enc.encode block.bytes).toList.map (· ++ "\n"))

/-- The selected key, recipient and method must agree with the author.
Only a field that the author omitted may be chosen by the provider. -/
private def checkProvider (fields : List Field) (result : Envelope) : Except String Unit := do
  let mut key := 0
  for f in fields do
    if f.key == "key_block" then
      key := key + 1
      continue
    let block ← if f.key.startsWith "key_" then pure result.keys[key]?
      else if f.key.startsWith "data_" then pure (some result.data)
      else if f.key.startsWith "digest_" && f.key != "digest_block" then pure result.digest
      else continue
    unless block.any (·.fields.contains f) do throw "PROTECT method or recipient changed"
  unless key == result.keys.size && result.digest.isSome == fields.any (·.key == "digest_block") do
    throw "PROTECT provider omitted a requested block"

/-- Preserve public metadata. The provider supplies the producing agent
and cipher fields. Its output must describe every requested recipient. -/
private def render (request : Request) (result : Envelope) : Except String String := do
  let fields := request.fields
  let enc ← match fields.find? (·.key == "encoding") with
    | some field => Encoding.ofField field
    | none => pure Encoding.base64
  checkProvider fields result
  let agents := result.header.filter fun f => ["encrypt_agent", "encrypt_agent_info"].contains f.key
  let select := fun names : List String => fields.filter (fun f => names.contains f.key)
  let publicFields := select ["author", "author_info"] ++ select ["decrypt_license", "runtime_license"] ++
    agents ++ select ["viewport", "comment"]
  let mut text := "`protect begin_protected\n" ++ String.join (publicFields.map renderField)
  for key in result.keys do text := text ++ renderBlock enc "key_block" key
  text := text ++ renderBlock enc "data_block" result.data
  if let some digest := result.digest then text := text ++ renderBlock enc "digest_block" digest
  return text ++ "`protect end_protected"

/-- Replace author envelopes while preserving all text outside their spans.
No source, secret or provider exception is copied into an error message. -/
def encrypt (service : Encrypt) (source : String) : IO (Except String String) := do
  let .ok directives := scanDirectives source | return .error "invalid PROTECT input"
  let mut text := ""
  let mut start := 0
  for request in directives.requests do
    let result ← try service request.fields (plaintext source request) catch _ => pure none
    let some envelope := result | return .error "PROTECT encryption failed"
    let .ok encoded := render request envelope | return .error "invalid PROTECT provider result"
    let .ok checked := scanDirectives encoded | return .error "invalid PROTECT output"
    unless checked.protectedRegions.size == 1 && checked.protectedRegions[0]?.any (·.span.stop ==
        encoded.utf8ByteSize) do return .error "invalid PROTECT output"
    text := text ++ sourceSlice source start request.span.start ++ encoded
    start := request.span.stop
  return .ok (text ++ sourceSlice source start source.utf8ByteSize)

end LeanVHDL.VHDLFrontEnd.Protect
