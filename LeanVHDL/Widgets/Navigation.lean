/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.VHDLFrontEnd.Elab
import LeanVHDL.Simulation.Basic

/-!
# Navigation from waveforms to VHDL declarations

A signal's syntax span belongs to its VHDL design. This module maps that span
to a document URI and UTF-16 range suitable for the Lean editor. It uses the
original quotation text, including comments and whitespace, so a jump works
even when the Lean buffer has unsaved edits.
-/

namespace LeanVHDL.Widgets

open Lean VHDLFrontEnd

/-- A design location and the module relative to which it was recorded. -/
abbrev SourceReference := Name × DesignLocation

/-- Quoted designs in command arguments can require explicit parentheses. -/
private partial def stripParens : Term → Term
  | `(($t)) => stripParens t
  | t => t

/-- Recover navigation information for a named design or a direct quotation.
A computed syntax tree can still be simulated without a source reference. -/
private def sourceReference? (stx : Syntax) : Elab.Term.TermElabM (Option SourceReference) := do
  let here := (← getEnv).mainModule
  if stx.isIdent then
    let some name ← observing? (resolveGlobalConstNoOverload stx) | return none
    let some loc := designLocations.find? (← getEnv) name | return none
    return some ((← findModuleOf? name).getD here, loc)
  if stx.isOfKind ``designQuote then
    return (DesignLocation.ofSyntax? (← getFileMap) stx[0][1]).map (here, ·)
  if stx.isOfKind ``designFile then
    return stx[1].isStrLit?.map fun path => (here, .included path)
  return none

/-- Capture the declaration reference during elaboration, before `#eval`
reduces the design term to a syntax tree. -/
elab "vhdlLocation% " source:term:max : term => do
  return toExpr (← sourceReference? (stripParens source).raw)

/-- A file map and identifier index shared by all signals of a single design. -/
structure SourceDocument where
  /-- URI of the Lean buffer or the original included file. -/
  uri : Lsp.DocumentUri
  /-- Start of the VHDL text in the host file, in zero-based UTF-16 coordinates. -/
  start : Lsp.Position
  /-- Coordinates relative to the VHDL source. -/
  text : FileMap
  /-- Identifier spans keyed by declaration start and identifier spelling. -/
  names : Std.HashMap (Nat × String) CST.Span

/-- Index individual identifiers so `signal a, b : bit` has two distinct destinations. -/
def SourceDocument.ofTree (tree : CST.Tree) (uri : Lsp.DocumentUri) (start : Lsp.Position) :
    SourceDocument := Id.run do
  let mut names := {}
  for decl in tree.find .signalDecl ++ tree.find .interfaceDecl do
    let some span := decl.span? | continue
    for t in decl.tokens do
      if t.text == ":" then break
      if t.kind == .identifier || t.kind == .extendedIdentifier then
        names := names.insert (span.start, t.text) t.span
  return {uri, start, text := FileMap.ofString tree.source, names}

/-- Resolve a module at the time the widget is requested. Compiled designs
remain portable across checkouts. Missing sources only disable navigation. -/
def SourceDocument.resolve (tree : CST.Tree) (ref : Option SourceReference) :
    CoreM (Option SourceDocument) := do
  let some (mod, loc) := ref | return none
  try
    let host ← if mod == (← getEnv).mainModule then
        pure (System.FilePath.mk (← getFileName))
      else do
        let some uri ← Server.documentUriFromModule? mod | return none
        let some path := System.Uri.fileUriToPath? uri | return none
        pure path
    let (path, start) := match loc with
      | .embedded line column => (host, Lsp.Position.mk line column)
      | .included name =>
        let file := System.FilePath.mk name
        (if file.isAbsolute then file else host.parent.getD "." / file, ⟨0, 0⟩)
    let absolute ← IO.FS.realPath path
    return some (ofTree tree (System.Uri.pathToUri absolute) start)
  catch _ => return none

/-- Map a VHDL span to its host document. Only the first line inherits
the column of the opening quotation. -/
def SourceDocument.spanLocation? (doc : SourceDocument) (target : CST.Span) :
    Option Lsp.Location := do
  guard (target.stop ≤ doc.text.source.utf8ByteSize)
  let position (offset : Nat) : Lsp.Position :=
    let p := doc.text.utf8PosToLspPos ⟨offset⟩
    ⟨doc.start.line + p.line, p.character + if p.line == 0 then doc.start.character else 0⟩
  return ⟨doc.uri, ⟨position target.start, position target.stop⟩⟩

/-- Resolve the identifier of a particular signal within its declaration. -/
def SourceDocument.location? (doc : SourceDocument) (signal : Simulation.Signal)
    (sourceIndex : Nat := 0) : Option Lsp.Location := do
  guard (signal.origin.source == sourceIndex)
  let span ← signal.origin.span
  doc.spanLocation? (doc.names.getD (span.start, signal.name) span)

end LeanVHDL.Widgets
