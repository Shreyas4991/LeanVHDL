/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.VHDLFrontEnd.Protect.Directives

/-!
# Text encodings for protected VHDL

Base64 and historical uuencode carry binary key, data and digest blocks
in graphic text. The byte count describes the binary block before encoding.
Neither encoding performs encryption or grants access to the block.
-/

namespace LeanVHDL.VHDLFrontEnd.Protect

/-- Required transport encodings from §24.1.3.1. -/
inductive Encoding where
  /-- MIME base64 with a maximum of 76 encoded characters per line. -/
  | base64
  /-- Historical Unix encoding with the byte count at the start of each line. -/
  | uuencode
  deriving BEq, Repr, Inhabited

/-- Resolve an already checked encoding description. -/
def Encoding.ofField (field : Field) : Except String Encoding := do
  match field.args.lookup "enctype" with
  | some "base64" => return .base64
  | some "uuencode" => return .uuencode
  | _ => throw "unsupported PROTECT encoding"

/-- Six-bit alphabet in the order used by MIME base64. -/
private def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

/-- Historical uuencode adds a space offset to each six-bit group. -/
private def digit (encoding : Encoding) (n : Nat) : Char :=
  if encoding == .base64 then alphabet[n % 64]! else Char.ofNat (32 + n % 64)

/-- Encode one group of up to three octets, padding only the last group. -/
private def encodeGroup (enc : Encoding) (data : ByteArray) (i : Nat) (line : String) : String :=
  let byte := fun j => if h : j < data.size then data[j].toNat else 0
  let value := byte i * 65536 + byte (i+1) * 256 + byte (i+2)
  let line := (line.push (digit enc (value / 262144))).push (digit enc (value / 4096))
  let line := line.push (if enc == .base64 && i+1 ≥ data.size then '=' else digit enc (value / 64))
  line.push (if enc == .base64 && i+2 ≥ data.size then '=' else digit enc value)

/-- Use 76 columns for MIME and up to 45 bytes per historical uuencode line.
The envelope supplies the file framing in place of a Unix file name. -/
def Encoding.encode (enc : Encoding) (data : ByteArray) : Array String := Id.run do
  let width := if enc == .base64 then 57 else 45
  let mut result := #[]
  for row in [:(data.size + width - 1) / width] do
    let i := row * width
    let count := min width (data.size - i)
    let mut line := if enc == .base64 then "" else String.singleton (digit enc count)
    for j in [i:i+count:3] do line := encodeGroup enc data j line
    result := result.push line
  return result

/-- Reject characters outside the chosen alphabet. Some uuencoders use a
grave accent instead of a space for a zero group. -/
private def sixBits (enc : Encoding) (c : Char) : Except String Nat := do
  let n := c.toNat
  if enc == .uuencode then
    if 32 ≤ n && n ≤ 96 then return (n - 32) % 64
  else
    if 'A' ≤ c && c ≤ 'Z' then return n - 65
    if 'a' ≤ c && c ≤ 'z' then return n - 97 + 26
    if c.isDigit then return n - 48 + 52
    if c == '+' then return 62
    if c == '/' then return 63
  throw "invalid PROTECT encoded character"

/-- Decode complete quartets. The expected number of bytes determines the
only legal positions for padding, including when a block spans lines. -/
private def decodeGroups (enc : Encoding) (chars : Array Char) (count : Nat)
    (previous : ByteArray) : Except String ByteArray := do
  unless chars.size == 4 * ((count + 2) / 3) do throw "PROTECT byte count mismatch"
  let start := previous.size
  let mut out := previous
  for i in [0:chars.size:4] do
    let remain := count - (out.size - start)
    let mut value := 0
    for j in [:4] do
      let c := chars[i+j]!
      let pad := enc == .base64 && j > remain
      if pad && c != '=' then throw "invalid PROTECT base64 padding"
      let bits ← if pad then pure 0 else sixBits enc c
      value := 64 * value + bits
    if (remain == 1 && value % 65536 != 0) || (remain == 2 && value % 256 != 0) then
      throw "nonzero PROTECT padding bits"
    out := out.push (value / 65536).toUInt8
    if remain > 1 then out := out.push (value / 256).toUInt8
    if remain > 2 then out := out.push value.toUInt8
  return out

/-- Validate line lengths and decode the declared octets without allocating
memory based on an untrusted byte count. -/
def Encoding.decode (enc : Encoding) (lines : Array String) (bytes : Nat) :
    Except String ByteArray := do
  if enc == .base64 then
    if lines.any (·.length > 76) then throw "PROTECT base64 line exceeds 76 characters"
    return ← decodeGroups enc (String.join lines.toList).toList.toArray bytes {}
  let mut out := ByteArray.empty
  for line in lines do
    let first :: rest := line.toList | throw "empty PROTECT uuencode line"
    let count ← sixBits enc first
    if count > 45 || out.size + count > bytes then throw "invalid PROTECT uuencode length"
    out ← decodeGroups enc rest.toArray count out
  unless out.size == bytes do throw "PROTECT byte count mismatch"
  return out

end LeanVHDL.VHDLFrontEnd.Protect
