/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Editor.Documentation
import LeanVHDL.ResolvedCore.Names

/-!
# VHDL interfaces shared by Lean modules

A named block publishes its primary units with module-relative jump
targets. Only units referenced by the current block enter the editor's
working library. A name exported by multiple blocks is left unresolved
unless the current block declares it itself.
-/

namespace LeanVHDL.Editor

open VHDLFrontEnd ResolvedCore

/-- A declaration address combines its source spelling and its exact Lean location. -/
structure Target where
  /-- Declaration, including its VHDL documentation. -/
  symbol : Symbol
  /-- Portable module name and selection range of the individual identifier. -/
  location : Lean.DeclarationLocation
  deriving Inhabited

/-- A local block or one imported primary unit. Token offsets are local to
this document. Jump targets always refer to the original Lean file. -/
structure Document where
  /-- Concrete source used by the VHDL indexer. -/
  file : SourceFile
  /-- Individual identifier locations keyed by declaration start and name. -/
  targets : Std.HashMap (Nat × String) Target
  deriving Inhabited

/-- Convert offsets against the live buffer. Lean records both Unicode scalar
columns and UTF-16 columns so imports require no filesystem access. -/
def document (file : Lean.FileMap) (modName : Lean.Name) (base : Nat)
    (tree : CST.Tree) : Document :=
  let targets := (symbols tree).map fun _ symbol =>
    let span := symbol.token.span
    let range := Lean.DeclarationRange.ofStringPositions file ⟨base + span.start⟩ ⟨base + span.stop⟩
    {symbol, location := ⟨modName, range⟩ : Target}
  {file := {name := modName.toString, tree}, targets}

/-- The compiler checks every token span against the length of its source.
An extracted unit starts at its first token's leading trivia. -/
private def rebase (offset : Nat) : CST.Tree → CST.Tree
  | .token t => .token { t with span := ⟨t.span.start - offset, t.span.stop - offset⟩ }
  | .node kind children => .node kind (children.map (rebase offset))

/-- Publish a standalone unit without losing its position in a multi-unit block. -/
def primaryDocument (file : Lean.FileMap) (modName : Lean.Name) (base : Nat)
    (tree : CST.Tree) : Document :=
  let offset := tree.tokens.head?.map fun t => t.span.start - t.leading.utf8ByteSize
  let offset := offset.getD 0
  document file modName (base + offset) (if offset == 0 then tree else rebase offset tree)

/-- Primary units addressable through WORK. Architectures keep their private regions. -/
def primaries (tree : CST.Tree) : List (String × CST.Tree) :=
  (View.children .designUnit tree).filterMap fun unit => do
    let some header := (View.nodes unit).find? fun child =>
      [.entityDecl, .packageDecl, .packageInstantiation, .contextDecl].any (child.kind? == some ·)
      | none
    let name ← (View.directTokens header).find? identifier
    return (name.canonical, .node .designFile [unit])

/-- Work-library references and primary names of separately written secondary units. -/
private def needs (tree : CST.Tree) : List String := Id.run do
  let mut result := []
  for name in tree.find .name do
    if let lib :: dot :: unit :: _ := name.tokens then
      if lib.canonical == "work" && dot.text == "." && identifier unit then
        result := unit.canonical :: result
  for body in tree.find .architectureBody do
    if let some name := (View.child? .name body).bind (·.tokens.head?) then
      result := name.canonical :: result
  for body in tree.find .packageBody do
    if let some name := (View.directTokens body).find? identifier then
      result := name.canonical :: result
  return result.eraseDups

/-- Multiple providers must never be resolved using import order. -/
abbrev Catalog := Std.HashMap String (List Document)

/-- Extend the editor catalog without changing the libraries used to evaluate a design. -/
def addPrimary (catalog : Catalog) (entry : String × Document) : Catalog :=
  catalog.insert entry.1 (entry.2 :: catalog.getD entry.1 [])

/-- Source zero is the block being edited. Follow each dependency at most once. -/
def dependencies (catalog : Catalog) (current : Document) : Array Document := Id.run do
  let mut seen := (primaries current.file.tree).map Prod.fst
  let mut docs := #[current]
  for i in [:catalog.size + 1] do
    let some doc := docs[i]? | break
    for name in needs doc.file.tree do
      if seen.contains name then continue
      seen := name :: seen
      let [unit] := catalog.getD name [] | continue
      docs := docs.push unit
  return docs

end LeanVHDL.Editor
