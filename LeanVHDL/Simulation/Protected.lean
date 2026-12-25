/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Simulation
import LeanVHDL.Simulation.Viewport
import LeanVHDL.ResolvedCore.Source
import LeanVHDL.VHDLFrontEnd.Protect.Author

/-!
# Running a protected VHDL design

The receiving application supplies a trusted service that owns the keys,
licenses and signature checks. A protected run exposes only a coarse result.
Decrypted text, paths, diagnostic details and traces stay out of public
results. Ordinary source and waveform commands never select this service.
-/

namespace LeanVHDL.Simulation

open VHDLFrontEnd VHDLFrontEnd.Protect ResolvedCore

/-- An authorized provider must select a permitted key,
decrypt the data and verify any signature before returning source bytes.
Return none on denial, missing keys or verification failure. -/
abbrev Decrypt := Envelope → IO (Option ByteArray)

/-- The caller learns only whether the protected simulation completed.
A denied envelope and an invalid protected design disclose no diagnostics. -/
inductive ProtectedResult where
  /-- The run reached quiescence, a requested time or successful termination. -/
  | completed
  /-- Execution stopped on a severity or returned an unsuccessful status. -/
  | failed
  /-- Authorization, decoding, analysis or execution could not complete. -/
  | unavailable
  deriving BEq, Repr

/-- A host maps permitted license names to trusted operations. A successful
lookup returns the entry point's result and an action to release a grant.
The release action may be a no-op when no exit is specified. -/
abbrev Acquire := Field → IO (Option (Nat × IO Unit))

/-- Keep decryption and execution grants separate. A failed operation
still releases all earlier grants in reverse order. -/
private structure Grants where
  /-- Caller-controlled registry. No library is loaded by name from the source. -/
  acquire : Acquire
  /-- Cleanup actions for grants in the current phase. -/
  exits : IO.Ref (List (IO Unit))
  /-- Licenses whose acquisition is deferred until execution. -/
  pending : IO.Ref (Array Field)
  /-- Access restrictions with locations in the final, expanded source. -/
  views : IO.Ref (Array Viewport.Rule)

/-- Refuse a missing entry point or a return value unequal to MATCH. -/
private def grant (g : Grants) (field : Field) : IO Bool := do
  let some expected := (field.args.lookup "match").bind String.toNat? | return false
  let some (status, release) ← g.acquire field | return false
  if status != expected then return false
  g.exits.modify (release :: ·)
  return true

/-- Try every release even when an earlier host callback throws. -/
private def releaseAll (g : Grants) : IO Unit := do
  let mut failed := false
  for release in ← g.exits.swap [] do
    try release catch _ => failed := true
  if failed then throw (IO.userError "license release failed")

/-- Clear and encrypted policies are cumulative. Check licenses in source
order and defer viewport checks until all declarations have been indexed. -/
private def policy (g : Grants) (fields : List Field) : IO Bool := do
  for field in fields do
    match field.key with
    | "decrypt_license" => unless ← grant g field do return false
    | "runtime_license" => g.pending.modify (·.push field)
    | _ => pure ()
  return true

/-- Strip only recognized policy lines. Preserve their terminating newlines
so that the neighboring tokens cannot fuse into a different identifier. -/
private def embedded (g : Grants) (source : String) (outer : List Field) :
    IO (Option (String × List Field)) := do
  let .ok directives := scanDecrypted source | return none
  let mut text := ""
  let mut start := 0
  let mut views := outer.filter (·.key == "viewport")
  for (span, fields) in directives.policy do
    unless ← policy g fields do return none
    views := fields.filter (·.key == "viewport") ++ views
    text := text ++ sourceSlice source start span.start
    start := span.stop
  return some (text ++ sourceSlice source start source.utf8ByteSize, views)

/-- Each viewport covers the expanded region, including nested envelopes.
The offset is relative to the beginning of the complete file. -/
private def recordViews (g : Grants) (views : List Field) (source : Nat)
    (span : CST.Span) : IO Unit := do
  for field in views do
    let name := (field.args.lookup "object").getD ""
    let access := ((field.args.lookup "access").getD "").toUpper
    g.views.modify (·.push {source, span, name, access})

/-- Resolve nested envelopes before parsing. Eight layers are supported
per §24.1.1. Each layer has its own authorization and signature checks. -/
private def processLayers (provider : Decrypt) (g : Grants) (source : String)
    (file offset remaining : Nat) : IO (Option String) := do
  let .ok directives := scanDirectives source | return none
  if directives.protectedRegions.isEmpty then return some source
  let n + 1 := remaining | return none
  let mut text := ""
  let mut start := 0
  for region in directives.protectedRegions do
    text := text ++ sourceSlice source start region.span.start
    unless ← policy g region.envelope.header do return none
    let some bytes ← provider region.envelope | return none
    let some (inner, views) ← embedded g (decodeSourceText bytes) region.envelope.header | return none
    let base := offset + text.utf8ByteSize
    let some body ← processLayers provider g inner file base n | return none
    recordViews g views file {start := base, stop := base + body.utf8ByteSize}
    text := text ++ body
    start := region.span.stop
  return some (text ++ sourceSlice source start source.utf8ByteSize)

/-- Release decryption grants before entering the runtime license phase. -/
private def simulate (provider : Decrypt) (g : Grants) (sources : List String)
    (top : Semantic.Concurrent.Top) (limits : Limits) : IO ProtectedResult := do
  let mut files := #[]
  for source in sources do
    let some text ← processLayers provider g source files.size 0 8 | return .unavailable
    let .ok file := SourceFile.ofText "protected" text | return .unavailable
    files := files.push file
  releaseAll g
  let .ok program := Semantic.Concurrent.analyzeFilesWithBounds files.toList false none
    | return .unavailable
  let some access := Viewport.bindRules program.behavior.library (← g.views.get) | return .unavailable
  unless Viewport.check program access do return .unavailable
  for field in ← g.pending.get do
    unless ← grant g field do return .unavailable
  let limits := {limits with redactPaths := true}
  let denied := Viewport.deniedBindings program access
  let .ok prepared := prepare program top limits denied | return .unavailable
  let .ok trace := runPrepared prepared limits | return .unavailable
  if trace.hasErrors || trace.completion == .severityLimit ||
      trace.completion.exitRequest?.any (fun request => request.status.any (· != 0)) then
    return .failed
  return .completed

/-- Run in a trusted host with no trace, messages, file output, source
navigation or hierarchy exported. License requests default to denial.
Provider exceptions and simulator diagnostics are deliberately suppressed. -/
def runProtected (provider : Decrypt) (sources : List String) (top : Semantic.Concurrent.Top)
    (limits : Limits := {}) (acquire : Acquire := fun _ => pure none) : IO ProtectedResult := do
  let grants : Grants := {
    acquire, exits := ← IO.mkRef [], pending := ← IO.mkRef #[], views := ← IO.mkRef #[]}
  try
    try simulate provider grants sources top limits
    finally releaseAll grants
  catch _ => return .unavailable

end LeanVHDL.Simulation
