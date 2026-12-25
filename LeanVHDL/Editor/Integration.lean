/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Editor.References
import LeanVHDL.VHDLFrontEnd.Elab

/-!
# VHDL hovers and definition links in the Lean editor

Lean's language server can display Markdown and jump to a declaration
inside a quotation. Named blocks publish primary units when compiled so
these links work across imports. Only an interactive session computes
references. Anonymous quotations are local to the current expression.
-/

namespace LeanVHDL.Editor

open Lean Elab VHDLFrontEnd

/-- This catalog is separate from the explicit input libraries of simulation and synthesis. -/
initialize interfaces : SimplePersistentEnvExtension (String × Document) Catalog ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addPrimary
    addImportedFn := fun modules => modules.foldl (fun c units => units.foldl addPrimary c) {}
  }

/-- Supply both operations through the same token range. Lean's delaborator info
allows custom Markdown without displaying a synthetic Lean type. -/
private def info (base : Nat) (link : Link) : Info :=
  let span := link.token.span
  let start : String.Pos.Raw := ⟨base + span.start⟩
  let stop : String.Pos.Raw := ⟨base + span.stop⟩
  let stx := Syntax.atom (.synthetic start stop true) link.token.text
  let markdown := match link.target with
    | some target => target.symbol.markdown
    | none => "No unique VHDL declaration is available for this formal."
  .ofDelabTermInfo {
    stx, elaborator := .anonymous, expr := mkSort Level.zero
    lctx := {}, expectedType? := none, location? := link.target.map (·.location)
    mkDocString? := some fun _ => pure markdown
  }

/-- Retain the checked command's definition and source location. The frontend
also works independently, without importing the semantic analyzer. -/
@[command_elab LeanVHDL.VHDLFrontEnd.commandBlock]
def elabDocumentedBlock : Command.CommandElab := fun stx => do
  elabCommandBlock stx
  let env ← getEnv
  unless env.contains ((← getCurrNamespace) ++ stx[2].getId) do return
  let body := stx[4]
  let some base := body.getPos? | return
  let .ok tree := parseDesignFile body.getAtomVal | return
  let file ← getFileMap
  if inServer.get (← getOptions) && (← getInfoState).enabled then
    for link in links (interfaces.getState env) (document file env.mainModule base.byteIdx tree) do
      pushInfoLeaf (info base.byteIdx link)
  for (key, unit) in primaries tree do
    modifyEnv fun e => interfaces.addEntry e (key, primaryDocument file env.mainModule base.byteIdx unit)

/-- A design term may refer to a named block but never exports new units. -/
@[term_elab LeanVHDL.VHDLFrontEnd.designQuote]
def elabDocumentedQuote : Term.TermElab := fun stx expected => do
  let value ← elabDesignQuote stx expected
  unless inServer.get (← getOptions) && (← getInfoState).enabled do return value
  let body := stx[0][1]
  let some base := body.getPos? | return value
  let .ok tree := parseDesignFile body.getAtomVal | return value
  let env ← getEnv
  let doc := document (← getFileMap) env.mainModule base.byteIdx tree
  for link in links (interfaces.getState env) doc do
    pushInfoLeaf (info base.byteIdx link)
  return value

end LeanVHDL.Editor
