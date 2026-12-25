/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Simulation.Protected

/-!
# Optional OpenSSL provider for protected VHDL

The host pins a cipher, authorized keys and a signing policy. An envelope
can select among those recipients but cannot choose a key file or change
the verification policy. This module is separate from the main library so
ordinary simulation and the editor never load a cryptographic provider.
-/

namespace LeanVHDL.OpenSSL

open VHDLFrontEnd.Protect

/-- Request one new key for a digital envelope, shared by all recipients. -/
@[extern "leanvhdl_session_key"]
private opaque sessionKey (length : UInt8) : IO ByteArray

/-- EVP uses its own padding and prefixes the ciphertext with a fresh IV. -/
@[extern "leanvhdl_cbc"]
private opaque cbc (key data : @& ByteArray) (method : UInt8) (encrypt : Bool) : IO ByteArray

/-- Encrypt or recover one session key using RSAES-OAEP. -/
@[extern "leanvhdl_rsa"]
private opaque rsa (pem data : @& ByteArray) (encrypt : Bool) : IO ByteArray

/-- Verification returns an empty buffer on success and throws on failure. -/
@[extern "leanvhdl_signature"]
private opaque signature (pem data signed : @& ByteArray) (method : UInt8)
    (sign : Bool) : IO ByteArray

/-- The host selects both the public identity and the authorized key bytes.
For RSA, provide the public PEM for wrapping or verification and the private
PEM for unwrapping or signing. Symmetric keys are binary octets. -/
structure Key where
  /-- Exact value of the relevant keyowner field. -/
  owner : String
  /-- Optional key identifier. An absent identifier differs from the empty string. -/
  name : Option String := none
  /-- Method authorized for this role. -/
  method : String
  /-- Secret bytes or in-memory PEM, supplied only by the trusted host. -/
  bytes : ByteArray

/-- Choose between a direct data key and a new session key per envelope. -/
inductive Mode where
  /-- Use a prearranged key for the encrypted data. -/
  | direct (key : Key)
  /-- Encrypt a new session key for each authorized recipient. -/
  | session (cipher : String) (recipients : Array Key)

/-- Security decisions are pinned outside the source file. Unsigned input
and historical algorithms each require an explicit host choice. -/
structure Profile where
  /-- Data encryption method and keys available in this host. -/
  mode : Mode
  /-- Signature key and required digest name. -/
  signer : Option (Key × String) := none
  /-- Permit envelopes without a signature only when signer is absent. -/
  allowUnsigned : Bool := false
  /-- Enable interoperability with DES-CBC, SHA-1 and MD5. -/
  legacy : Bool := false

/-- A fixed dispatch table prevents directives from selecting arbitrary algorithms. -/
private def cipher (p : Profile) (name : String) : IO (UInt8 × UInt8) := do
  match name with
  | "aes128-cbc" => return (0, 16)
  | "aes192-cbc" => return (1, 24)
  | "aes256-cbc" => return (2, 32)
  | "des-cbc" => if p.legacy then return (3, 8)
  | _ => pure ()
  throw (IO.userError "unavailable data method")

/-- The digest is selected independently from the recipient cipher. -/
private def digest (p : Profile) (key : Key) (name : String) : IO UInt8 := do
  if key.method == "rsa" then
    if name == "sha256" then return 0
    if p.legacy && name == "sha1" then return 1
    if p.legacy && name == "md5" then return 2
  throw (IO.userError "unavailable signature method")

/-- Produce the ordered identity and method expressions for a block. -/
private def attributes (kind : String) (key : Key) : List Field :=
  let names := key.name.toList.map fun name => {key := kind ++ "_keyname", value := name : Field}
  let method := if kind == "digest" then "digest_key_method" else kind ++ "_method"
  [{key := kind ++ "_keyowner", value := key.owner}] ++ names ++
    [{key := method, value := key.method}]

/-- Compare all method and identity fields. Encoding has already been checked. -/
private def matchesBlock (block : Block) (fields : List Field) : Bool :=
  block.fields.filter (·.key != "encoding") == fields

/-- Each recipient receives a separate encryption of the same session key. -/
private def wrap (p : Profile) (key : Key) (data : ByteArray) (encrypt : Bool) : IO ByteArray := do
  if key.method == "rsa" then return ← rsa key.bytes data encrypt
  return ← cbc key.bytes data (← cipher p key.method).1 encrypt

/-- Construct the data block and all recipient blocks together. -/
private def sealData (p : Profile) (data : ByteArray) : IO (Array Block × Block) := do
  match p.mode with
  | .direct key =>
    let bytes ← cbc key.bytes data (← cipher p key.method).1 true
    return (#[], {fields := attributes "data" key, bytes})
  | .session name recipients =>
    if recipients.isEmpty then throw (IO.userError "no recipients")
    let (method, length) ← cipher p name
    let secret ← sessionKey length
    let keys ← recipients.mapM fun key => do
      return {fields := attributes "key" key, bytes := ← wrap p key secret true : Block}
    let bytes ← cbc secret data method true
    return (keys, {fields := [{key := "data_method", value := name}], bytes})

/-- The author API checks this profile against the complete request before
emitting any envelope. Host-only defaults apply to omitted specifications. -/
def encrypt (p : Profile) : Encrypt := fun _ data => do
  try
    let (keys, payload) ← sealData p data
    let mut signed := none
    if let some (key, name) := p.signer then
      let bytes ← signature key.bytes data {} (← digest p key name) true
      let fields := attributes "digest" key ++ [{key := "digest_method", value := name}]
      signed := some {fields, bytes : Block}
    else if !p.allowUnsigned then return none
    return some {
      header := [{key := "encrypt_agent", value := "LeanVHDL OpenSSL"}],
      keys, data := payload, digest := signed}
  catch _ => return none

/-- A receiver may hold only one of the keys listed in the envelope. -/
private def recover (p : Profile) (env : Envelope) : IO ByteArray := do
  match p.mode with
  | .direct key =>
    if env.keys.isEmpty && matchesBlock env.data (attributes "data" key) then
      return ← cbc key.bytes env.data.bytes (← cipher p key.method).1 false
  | .session name recipients =>
    if matchesBlock env.data [{key := "data_method", value := name}] then
      for key in recipients do
        if let some block := env.keys.find? (matchesBlock · (attributes "key" key)) then
          let secret ← wrap p key block.bytes false
          return ← cbc secret env.data.bytes (← cipher p name).1 false
  throw (IO.userError "unavailable recipient")

/-- Verify a signature against the pinned key and digest before returning
source to the simulator. A missing or unexpected signature fails closed. -/
def decrypt (p : Profile) : Simulation.Decrypt := fun env => do
  try
    match p.signer, env.digest with
    | none, none => if p.allowUnsigned then return some (← recover p env)
    | some (key, name), some block =>
      let fields := attributes "digest" key ++ [{key := "digest_method", value := name}]
      unless matchesBlock block fields do return none
      let data ← recover p env
      discard (signature key.bytes data block.bytes (← digest p key name) false)
      return some data
    | _, _ => pure ()
    return none
  catch _ => return none

end LeanVHDL.OpenSSL
