/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Elab

/-!
# Displaying concrete syntax as VHDL

The delaborators render closed syntax trees as VHDL quotations in Lean's pretty printer.
They reconstruct and reparse the text, then compare the entire tree, including token spans
and comments, before choosing quotation syntax.

Open terms and trees that fail this round trip retain their ordinary Lean constructor
display.
-/

namespace LeanVHDL.VHDLFrontEnd
open Lean Meta PrettyPrinter Delaborator SubExpr

private partial def sourceOfTreeExpr (e : Expr) : MetaM (Option String) := do
  let e := e.consumeMData
  let args := e.getAppArgs
  if e.isAppOfArity ``CST.Tree.token 1 then
    let t := args[0]!
    if !t.isAppOfArity ``CST.Token.mk 4 then return none
    let ts := t.getAppArgs
    return do
      let text ← getStringValue? ts[1]!
      let leading ← getStringValue? ts[2]!
      return leading ++ text
  else if e.isAppOfArity ``CST.Tree.node 2 then
    let some children ← getListLit? args[1]! | return none
    let mut result := ""
    for child in children do
      let some text ← sourceOfTreeExpr child | return none
      result := result ++ text
    return some result
  else return none

private def fragmentOfKind (name : Name) : Option Fragment :=
  if name == ``CST.Kind.designFile then some .design
  else if name == ``CST.Kind.expression then some .expression
  else if name == ``CST.Kind.declarations then some .declaration
  else if name == ``CST.Kind.sequentialStatements then some .sequential
  else if name == ``CST.Kind.concurrentStatements then some .concurrent
  else none

/-- Construct quotation syntax without routing VHDL through Lean's tokenizer. -/
def quotationSyntax (fragment : Fragment) (source : String) : Term := Id.run do
  -- Lean's formatter indents multiline atoms and may insert boundary spaces.
  -- Use a string quotation whenever that would change concrete source bytes.
  if source.contains '\n' || source.contains '\r' ||
      !source.startsWith " " || !source.endsWith " " ||
      (source.splitOn "|]").length > 1 then
    let k := match fragment with
      | .design => ``designString
      | .expression => ``expressionString
      | .declaration => ``declarationString
      | .sequential => ``sequentialString
      | .concurrent => ``concurrentString
    let keyword := match fragment with
      | .design => "vhdl%"
      | .expression => "vhdl_expr%"
      | .declaration => "vhdl_decl%"
      | .sequential => "vhdl_seq%"
      | .concurrent => "vhdl_conc%"
    return ⟨.node .none k #[mkAtom keyword, Syntax.mkStrLit source]⟩
  let (kind, inner, delimiter) := match fragment with
    | .design => (``designQuote, ``sourceSyntax, "[vhdl|")
    | .expression => (``expressionQuote, ``expressionSyntax, "[vhdl_expr|")
    | .declaration => (``declarationQuote, ``declarationSyntax, "[vhdl_decl|")
    | .sequential => (``sequentialQuote, ``sequentialSyntax, "[vhdl_seq|")
    | .concurrent => (``concurrentQuote, ``concurrentSyntax, "[vhdl_conc|")
  return ⟨.node .none kind #[.node .none inner
    #[mkAtom delimiter, mkAtom source, mkAtom "|]"]]⟩

@[delab app.LeanVHDL.VHDLFrontEnd.CST.Tree.node]
def unexpandTree : Delab := do
  let e ← getExpr
  guard (!e.hasFVar && !e.hasMVar)
  let args := e.getAppArgs
  guard (args.size == 2)
  let .const name _ := args[0]!.getAppFn | failure
  let some fragment := fragmentOfKind name | failure
  let some source ← sourceOfTreeExpr e | failure
  let .ok tree := parse fragment source | failure
  guard (← isDefEq e (toExpr tree))
  return quotationSyntax fragment source

/-- Display a compact quotation only if reparsing reproduces every packed record.
A matching source string by itself would miss edits to the syntax tree. -/
@[delab app.LeanVHDL.VHDLFrontEnd.CST.Packed.toTree]
def unexpandPacked : Delab := do
  let e ← getExpr
  guard (e.isAppOfArity ``CST.Packed.toTree 1 && !e.hasFVar && !e.hasMVar)
  let data := e.appArg!.consumeMData
  guard (data.isAppOfArity ``CST.Packed.mk 4)
  let some source := getStringValue? data.getAppArgs[0]! | failure
  for fragment in [Fragment.design, .expression, .declaration, .sequential, .concurrent] do
    if let .ok tree := parse fragment source then
      if data == toExpr (CST.Packed.encode source tree) then
        return quotationSyntax fragment source
  failure

end LeanVHDL.VHDLFrontEnd
