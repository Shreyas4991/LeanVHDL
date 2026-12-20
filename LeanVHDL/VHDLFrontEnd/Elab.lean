/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Syntax

/-!
# Elaborating embedded VHDL

The term and command elaborators turn embedded VHDL into Lean expressions of type
`CST.Tree`. Quoted fragments, string literals and source files all pass through
`elaborateSource`, which parses the text and reports source diagnostics.

Named command blocks produce ordinary Lean definitions. Relative file paths resolve from the
directory of the enclosing Lean file.
-/

namespace LeanVHDL.VHDLFrontEnd
open Lean Elab Term

/-- Elaborate to constructor data, so later proofs do not depend on running a parser. -/
def elaborateSource (fragment : Fragment) (source : String) : TermElabM Expr := do
  match parse fragment source with
  | .ok tree => return toExpr tree
  | .error d => throwError "VHDL {d.format source}"

private def elaborateQuote (fragment : Fragment) (stx : Syntax) : TermElabM Expr :=
  elaborateSource fragment stx[0][1].getAtomVal

private def elaborateString (fragment : Fragment) (stx : Syntax) : TermElabM Expr :=
  elaborateSource fragment (stx[1].isStrLit?.getD "")

@[term_elab designQuote] def elabDesignQuote : TermElab := fun stx _ => elaborateQuote .design stx
@[term_elab expressionQuote] def elabExpressionQuote : TermElab := fun stx _ => elaborateQuote .expression stx
@[term_elab declarationQuote] def elabDeclarationQuote : TermElab := fun stx _ => elaborateQuote .declaration stx
@[term_elab sequentialQuote] def elabSequentialQuote : TermElab := fun stx _ => elaborateQuote .sequential stx
@[term_elab concurrentQuote] def elabConcurrentQuote : TermElab := fun stx _ => elaborateQuote .concurrent stx

@[term_elab designString] def elabDesignString : TermElab := fun stx _ => elaborateString .design stx
@[term_elab expressionString] def elabExpressionString : TermElab := fun stx _ => elaborateString .expression stx
@[term_elab declarationString] def elabDeclarationString : TermElab := fun stx _ => elaborateString .declaration stx
@[term_elab sequentialString] def elabSequentialString : TermElab := fun stx _ => elaborateString .sequential stx
@[term_elab concurrentString] def elabConcurrentString : TermElab := fun stx _ => elaborateString .concurrent stx

@[term_elab designFile] def elabDesignFile : TermElab := fun stx _ => do
  let path := System.FilePath.mk (stx[1].isStrLit?.getD "")
  let sourcePath := System.FilePath.mk (← readThe Lean.Core.Context).fileName
  let path := if path.isAbsolute then path else sourcePath.parent.getD "." / path
  let source ← IO.FS.readFile path
  elaborateSource .design source

/-- Reuse the checked quotation elaborator and normal Lean definition machinery. -/
private def elaborateCommandBlock (fragment : Fragment) : Command.CommandElab := fun stx => do
  let name : Ident := ⟨stx[2]⟩
  let source := Syntax.mkStrLit stx[4].getAtomVal
  let doc : Option (TSyntax ``Parser.Command.docComment) :=
    if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let value : Term ← match fragment with
    | .design => `(vhdl% $source:str)
    | .expression => `(vhdl_expr% $source:str)
    | .declaration => `(vhdl_decl% $source:str)
    | .sequential => `(vhdl_seq% $source:str)
    | .concurrent => `(vhdl_conc% $source:str)
  Command.elabCommand (← `(command|
    $[$doc:docComment]? def $name : CST.Tree := $value))

@[command_elab commandBlock]
def elabCommandBlock : Command.CommandElab := elaborateCommandBlock .design
@[command_elab expressionBlock]
def elabExpressionBlock : Command.CommandElab := elaborateCommandBlock .expression
@[command_elab declarationBlock]
def elabDeclarationBlock : Command.CommandElab := elaborateCommandBlock .declaration
@[command_elab sequentialBlock]
def elabSequentialBlock : Command.CommandElab := elaborateCommandBlock .sequential
@[command_elab concurrentBlock]
def elabConcurrentBlock : Command.CommandElab := elaborateCommandBlock .concurrent

end LeanVHDL.VHDLFrontEnd
