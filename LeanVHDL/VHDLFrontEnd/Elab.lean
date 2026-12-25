/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.File
import LeanVHDL.VHDLFrontEnd.Location
import LeanVHDL.VHDLFrontEnd.Syntax
import LeanVHDL.VHDLFrontEnd.Packed

/-!
# Elaborating embedded VHDL

The term and command elaborators turn embedded VHDL into Lean expressions of type
`CST.Tree`. Quoted fragments, string literals and source files all pass through
`elaborateSource`, which parses the text and reports source diagnostics.

Named command blocks and `#include_vhdl` produce ordinary Lean definitions. Relative paths
resolve from the directory of the enclosing Lean file.
-/

namespace LeanVHDL.VHDLFrontEnd
open Lean Elab Term

/-- Bound both the source size and the number of token constructors.
A compact design with many operators can exhaust Lean's elaboration
depth even when its text fits in a few kilobytes. -/
private def useConstructors (tree : CST.Tree) (source : String) : Bool :=
  source.utf8ByteSize ≤ 4096 && tree.tokens.length ≤ 128

/-- Parse once during elaboration. Small fragments use constructors directly. For
large quotations check the compact representation against the complete parsed tree
before embedding it, including token spans and trivia. -/
def elaborateSource (fragment : Fragment) (source : String)
    (fileName : Option String := none) : TermElabM Expr := do
  match parse fragment source with
  | .ok tree =>
    unless tree.source == source do
      throwError "VHDL quotation failed to preserve the source text"
    if useConstructors tree source then
      return toExpr tree
    let data := CST.Packed.encode source tree
    unless data.decode? == some tree do
      throwError "VHDL quotation failed to preserve the parsed syntax tree"
    return mkApp (mkConst ``CST.Packed.toTree) (toExpr data)
  | .error d =>
    if let some name := fileName then
      throwError "{name}:{d.format source}"
    throwError "VHDL {d.format source}"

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

/-- Resolve paths relative to the importing module and report errors at the path literal. -/
@[term_elab designFile] def elabDesignFile : TermElab := fun stx _ => withRef stx[1] do
  let some name := stx[1].isStrLit? | throwUnsupportedSyntax
  let path := System.FilePath.mk name
  let sourcePath := System.FilePath.mk (← getFileName)
  let path := if path.isAbsolute then path else sourcePath.parent.getD "." / path
  let source ← readSourceText path
  elaborateSource .design source (some name)

/-- Register the location only after Lean has accepted the declaration. -/
private def recordLocation (id : Ident) (location : DesignLocation) : Command.CommandElabM Unit := do
  let env ← getEnv
  let name := (← getCurrNamespace) ++ id.getId
  if env.contains name && !designLocations.contains env name then
    modifyEnv fun e => designLocations.insert e name location

/-- Declare the included design in the current namespace. Expanding to `vhdl_file%`
keeps path resolution, syntax checks and the resulting tree identical for both forms. -/
@[command_elab includeVhdl]
def elabIncludeVhdl : Command.CommandElab := fun stx => do
  let file := stx[2]
  let path := file.isStrLit?.getD file.getId.toString
  let some stem := (System.FilePath.mk path).fileStem
    | throwErrorAt file "expected a VHDL file name"
  let name : Ident := if stx[3].isNone then mkIdentFrom file (.mkSimple stem)
    else ⟨stx[3][1]⟩
  let doc : Option (TSyntax ``Parser.Command.docComment) :=
    if stx[0].isNone then none else some ⟨stx[0][0]⟩
  let literal := Syntax.mkStrLit path (SourceInfo.fromRef file)
  Command.elabCommand (← `(command|
    $[$doc:docComment]? def $name : CST.Tree := vhdl_file% $literal:str))
  recordLocation name (.included path)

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
  if let .design := fragment then
    if let some location := DesignLocation.ofSyntax? (← getFileMap) stx[4] then
      recordLocation name location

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
