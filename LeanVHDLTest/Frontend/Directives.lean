/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Simulation.Protected

/-!
# Tool directives and source protection

These checks follow directives from the original source through envelope
processing and a protected simulation. A fixed public test vector stands in
for the key service so the suite needs no keys, network or external tools.
-/

namespace LeanVHDL.VHDLFrontEnd.DirectiveTests

open Protect Simulation

/-- Identify the failed invariant without printing the submitted source. -/
private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- Vendor instructions keep their case and position. Only real instructions count. -/
private def vendor : IO Unit := do
  let text := "-- `ignored\r\n` Vendor_1 option é\r`\\A__B\\ here\n\"`protect\""
  let .ok directives := scanDirectives text | throw (IO.userError "vendor directive rejected")
  let #[first, second] := directives.vendor | throw (IO.userError "miscounted vendor instructions")
  check (first.name == "Vendor_1" && first.arguments == " option é" &&
    sourceSlice text first.span.start first.span.stop == "` Vendor_1 option é" &&
    second.name == "\\A__B\\") "vendor directive spelling or span changed"
  for bad in ["`bad__id", "`bad_", "`entity", "`vendor\targ", "`vendor λ", "`\\\\"] do
    check (lex bad).toOption.isNone "malformed vendor instruction accepted"
  let .error d := lex "-- title\r\n`vendor ok\r#" | throw (IO.userError "invalid token accepted")
  check ((d.format "-- title\r\n`vendor ok\r#").startsWith "3:1:") "directive line count"

/-- Exercise the two alphabets, final padding, line breaks and declared lengths. -/
private def encodings : IO Unit := do
  check (Encoding.base64.encode "foo".toUTF8 == #["Zm9v"]) "base64 alphabet"
  check (Encoding.uuencode.encode "Cat".toUTF8 == #["#0V%T"]) "uuencode alphabet"
  for enc in [Encoding.uuencode, .base64] do
    for size in [1, 2, 3, 44, 45, 46, 57, 58, 256] do
      let bytes := ByteArray.mk ((Array.range size).map Nat.toUInt8)
      let lines := enc.encode bytes
      let .ok decoded := enc.decode lines size | throw (IO.userError "codec round trip failed")
      check (decoded == bytes) "transport changed a byte"
      check (enc.decode lines (size+1)).toOption.isNone "wrong transport byte count accepted"
  for bad in ["Zh==", "Zg=a", "Zg!!", "Zg=", "Z=g="] do
    check (Encoding.base64.decode #[bad] 1).toOption.isNone "invalid padding accepted"

/-- A complete design whose final newline is part of the encrypted input. -/
private def body := r#"entity bench is
end entity;

architecture rtl of bench is
begin
  assert true severity failure;
end architecture;
"#

/-- Direct encryption with an explicitly named test key owner. -/
private def source := r#"`protect author="a, ""quoted"" name"
`protect data_keyowner="fixture", data_method="aes128-cbc", begin
"# ++ body ++ "`protect end"

/-- OpenSSL AES-128-CBC output for body with a zero test key and IV bytes
0 through 15. The first 16 bytes of the block are that public test IV. -/
private def encoded := r#"`protect begin_protected
`protect author="a, ""quoted"" name"
`protect encrypt_agent="fixture"
`protect data_keyowner="fixture"
`protect data_method="aes128-cbc"
`protect encoding=(enctype="base64",bytes=144)
`protect data_block
AAECAwQFBgcICQoLDA0ODxYF9MSShrRN+nqYQuQtJR2A20Q/inT8lQHR0a90qijDxAfju2CqmKh+
dX7k6iE2D2k6KRZti3EOUt4aWs4R7zPJ202xNU+IN0g9hOVPzYKmq7E1yCJ29YgK2mF87J7tth0E
oeIvUsB6IEl1W4CqMa5xReoUsIUpSYwh4i/OhzBS
`protect end_protected"#

/-- Ordinary parsing must retain plaintext and reject encrypted input.
Envelope inspection validates metadata before asking for a key. -/
private def envelopes : IO Envelope := do
  let .ok tree := parseDesignFile source | throw (IO.userError "author text rejected")
  check (tree.source == source && (lex encoded).toOption.isNone) "incorrect envelope boundary"
  let .ok result := scanDirectives encoded | throw (IO.userError "protected input rejected")
  let #[region] := result.protectedRegions | throw (IO.userError "missing protected region")
  check (region.envelope.data.bytes.size == 144) "ciphertext length"
  for bad in [encoded.replace "144" "143", encoded.replace "encrypt_agent" "author",
      encoded.replace "data_keyowner" "key_keyowner", encoded.replace "`protect end_protected" "",
      source.replace "begin\n" "begin_bad\n", source.replace "data_method" "data_keyowner",
      source.replace "`protect end" "", "`protect unknown=\"test\"\n"] do
    check (scanDirectives bad).toOption.isNone "invalid protection metadata accepted"
  return region.envelope

/-- Only the exact public fixture has an authorized result in these tests. -/
private def service (fixture : Envelope) : Encrypt := fun _ bytes => do
  return if bytes == body.toUTF8 then some fixture else none

/-- Denials and errors cannot pass through as a successfully simulated design. -/
private def protectedExecution (fixture : Envelope) : IO Unit := do
  let top := { entity := "bench" : ResolvedCore.Semantic.Concurrent.Top }
  let read : Decrypt := fun e => pure (if e.data.bytes == fixture.data.bytes then some body.toUTF8 else none)
  check ((← runProtected read [encoded] top) == .completed) "protected design did not execute"
  for rejected in [fun _ => pure none, fun _ => throw (IO.userError "private"),
      fun _ => pure (some encoded.toUTF8)] do
    check ((← runProtected rejected [encoded] top) == .unavailable) "authorization or depth error"
  let failure := body.replace "assert true" "assert false"
  check ((← runProtected (fun _ => pure (some failure.toUTF8)) [encoded] top) == .failed)
    "protected failure lost"

/-- The registry is called once per license and only for the correct phase.
An inner runtime license remains mandatory after successful decryption. -/
private def licenses : IO Unit := do
  let top := { entity := "bench" : ResolvedCore.Semantic.Concurrent.Top }
  let spec := r#"=(library="host",entry="acquire",feature="test",exit="release",match=7)"#
  let locked := encoded.replace "`protect encrypt_agent"
    ("`protect decrypt_license" ++ spec ++ "\n`protect encrypt_agent")
  let inner := "`protect runtime_license" ++ spec ++ "\n" ++ body
  let calls ← IO.mkRef (#[] : Array String)
  let acquire : Acquire := fun field => do
    calls.modify (·.push field.key)
    return some (7, calls.modify (·.push ("release " ++ field.key)))
  let decrypt : Decrypt := fun _ => do
    calls.modify (·.push "decrypt")
    return some inner.toUTF8
  check ((← runProtected decrypt [locked] top) == .unavailable && (← calls.get).isEmpty)
    "decrypted without a license"
  check ((← runProtected decrypt [locked] top {} acquire) == .completed) "licensed run denied"
  check ((← calls.get) == #["decrypt_license", "decrypt", "release decrypt_license",
    "runtime_license", "release runtime_license"]) "wrong license lifetime"
  calls.set #[]
  let denied := locked.replace "match=7" "match=8"
  check ((← runProtected decrypt [denied] top {} acquire) == .unavailable &&
    (← calls.get) == #["decrypt_license"]) "license mismatch ignored"
  calls.set #[]
  let broken : Decrypt := fun _ => throw (IO.userError "unavailable")
  check ((← runProtected broken [locked] top {} acquire) == .unavailable &&
    (← calls.get) == #["decrypt_license", "release decrypt_license"]) "leaked decryption grant"

/-- Nested authorizations have independent keys. The depth limit allows
eight successful layers and stops before calling a ninth provider. -/
private def nested : IO Unit := do
  for depth in [8, 9] do
    let calls ← IO.mkRef 0
    let decrypt : Decrypt := fun _ => do
      calls.modify (· + 1)
      return some (if (← calls.get) == depth then body.toUTF8 else encoded.toUTF8)
    let result ← runProtected decrypt [encoded] {entity := "bench"}
    check ((← calls.get) == 8 && result == (if depth == 8 then .completed else .unavailable))
      "protected nesting boundary"

/-- Alternative recipients use a single encrypted payload. Signature metadata
survives transport and any verification failure prevents execution. -/
private def recipients : IO Unit := do
  let key := r#"`protect key_keyowner="A",key_method="rsa"
`protect encoding=(enctype="base64",bytes=1),key_block
QQ==
"#
  let digest := r#"`protect digest_keyowner="B",digest_key_method="rsa",digest_method="sha1"
`protect encoding=(enctype="base64",bytes=1),digest_block
Qg==
"#
  let text := (encoded.replace "`protect data_keyowner=\"fixture\"\n" (key ++ key)).replace
    "`protect end_protected" (digest ++ "`protect end_protected")
  let .ok result := scanDirectives text | throw (IO.userError "session key blocks rejected")
  let #[region] := result.protectedRegions | throw (IO.userError "missing encrypted payload")
  check (region.envelope.keys.size == 2 && region.envelope.digest.any (·.bytes.data == #[66]))
    "recipient or signature lost"
  let reject : Decrypt := fun e => pure (if e.digest.isSome then none else some body.toUTF8)
  check ((← runProtected reject [text] {entity := "bench"}) == .unavailable)
    "signature failure ignored"

/-- Decrypted declarations are spliced into an ordinary architecture.
The first comment uses a multibyte character to check byte offsets. -/
private def mixed (access outside : String) (inside := "") (extra := "")
    (additional : List String := []) :
    IO ProtectedResult := do
  let header := r#"entity bench is
end entity;

architecture rtl of bench is
  -- café
"#
  let view := "`protect viewport=(object=\"BENCH:rtl.sample\",access=\"" ++ access ++ "\")\n"
  let region := encoded.replace "`protect data_keyowner" (view ++ "`protect data_keyowner")
  let payload := extra ++ "  signal sample : bit := '1';\nbegin\n" ++ inside ++ "\n"
  let text := header ++ region ++ "\n" ++ outside ++ "\nend architecture;"
  runProtected (fun _ => pure (some payload.toUTF8)) (additional ++ [text]) {entity := "bench"}

/-- A write-only target does not authorize the same object on the right.
An embedded policy cannot relax the restriction in the public envelope. -/
private def viewports : IO Unit := do
  let read := "  assert sample = '1' severity failure;"
  let write := "  sample <= '0';"
  check ((← mixed "R" read) == .completed) "permitted read refused"
  check ((← mixed "R" write) == .unavailable) "read-only object updated"
  check ((← mixed "w" write) == .completed) "permitted update refused"
  check ((← mixed "W" read) == .unavailable) "write-only object read"
  check ((← mixed "W" "  sample <= sample;") == .unavailable) "read during write"
  check ((← mixed "W" "" read) == .completed) "internal read refused"
  check ((← mixed "RW" "  sample <= sample;") == .completed) "read-write access denied"
  let extra := "`protect viewport=(object=\"bench:RTL.SAMPLE\",access=\"rw\")\n"
  check ((← mixed "r" read "" extra) == .unavailable) "conflicting viewport accepted"

/-- A local variable hiding a signal has independent permissions. An alias
of the signal and an OUT actual both refer to the original object. -/
private def viewportScope : IO Unit := do
  let shadow := r#"  process
    variable sample : bit := '0';
  begin
    sample := '1';
    assert sample = '1' severity failure;
    wait;
  end process;"#
  check ((← mixed "R" shadow) == .completed) "homonym inherited another object's restriction"
  let aliasRead := r#"  process
    alias copy is sample;
  begin
    assert copy = '1' severity failure;
    wait;
  end process;"#
  check ((← mixed "R" aliasRead) == .completed) "permitted alias read refused"
  check ((← mixed "W" aliasRead) == .unavailable) "alias bypassed write-only policy"
  let viaCall := r#"  process
    procedure drive(signal target : out bit) is
    begin
      target <= '1';
    end procedure;
  begin
    drive(sample);
    wait;
  end process;"#
  check ((← mixed "W" viaCall) == .completed) "output actual refused"
  check ((← mixed "R" viaCall) == .unavailable) "output actual bypassed read-only policy"

/-- The declarations used for an external name and a local alias
are resolved at different stages. Both operations must honor the grant. -/
private def viewportReferences : IO Unit := do
  let viaPath := "  assert <<signal .bench.sample : bit>> = '1' severity failure;"
  check ((← mixed "R" viaPath) == .completed) "permitted external read refused"
  check ((← mixed "W" viaPath) == .unavailable) "external path escaped policy"
  let viaAlias := r#"  process
    alias copy is sample;
  begin
    copy <= '0';
    wait;
  end process;"#
  check ((← mixed "W" viaAlias) == .completed) "alias update refused"
  check ((← mixed "R" viaAlias) == .unavailable) "alias escaped read-only policy"

/-- A port map reads an input actual and updates an output actual.
The provider supplies declarations for one architecture in a separate file. -/
private def viewportPorts : IO Unit := do
  let child := r#"entity child is
  port (x : in bit; y : out bit);
end entity;

architecture rtl of child is
begin
  y <= x;
end architecture;"#
  let header := r#"entity bench is
end entity;

architecture rtl of bench is
"#
  let declarations := "  signal sample, other : bit;\nbegin\n"
  let provider : Decrypt := fun _ => pure (some declarations.toUTF8)
  for access in ["R", "W"] do
    let view := "`protect viewport=(object=\"bench:rtl.sample\",access=\"" ++ access ++ "\")\n"
    let region := encoded.replace "`protect data_keyowner" (view ++ "`protect data_keyowner")
    for reading in [true, false] do
      let args := if reading then "sample, other" else "other, sample"
      let instanceText := "\n  u : entity work.child port map (" ++ args ++ ");\nend architecture;"
      let result ← runProtected provider [child, header ++ region ++ instanceText] {entity := "bench"}
      let permitted := reading == (access == "R")
      check (result == (if permitted then .completed else .unavailable))
        s!"incorrect viewport decision for {access} port map {args}"

/-- An initializer can name an external object before later instances exist.
Matching the final identifier alone would refuse the legal read of the
other instance's signal. -/
private def viewportBindings : IO Unit := do
  let child := r#"entity child is
end entity;

architecture rtl of child is
  signal sample : bit := '1';
begin
end architecture;
"#
  let useChild := r#"  u : entity work.child;
  process
    alias observed is <<signal .bench.u.sample : bit>>;
    constant first : bit := observed;
  begin
    assert first = '1' severity failure;
    wait;
  end process;"#
  let self := useChild.replace ".bench.u.sample" ".bench.sample"
  for (test, expected) in [(useChild, ProtectedResult.completed), (self, .unavailable)] do
    let result ← mixed "W" test (additional := [child])
    check (result == expected) "wrong object selected for early external binding"

/-- Run the lexical, transport and end-to-end envelope checks. -/
def run : IO Unit := do
  vendor
  encodings
  let fixture ← envelopes
  let .ok text ← encrypt (service fixture) ("-- before\n" ++ source ++ "\n-- after")
    | throw (IO.userError "author request rejected")
  check (text == "-- before\n" ++ encoded ++ "\n-- after") "encryption changed public text"
  check (← encrypt (service fixture) (source.replace "fixture" "other")).toOption.isNone
    "provider silently substituted a key owner"
  protectedExecution fixture
  licenses
  nested
  recipients
  viewports
  viewportScope
  viewportReferences
  viewportPorts
  viewportBindings

end LeanVHDL.VHDLFrontEnd.DirectiveTests
