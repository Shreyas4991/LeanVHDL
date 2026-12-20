/-
Copyright (c) 2026 CircleanN Authors.
Authors: CircleanN Authors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Elab

/-!
# CST unexpansion

Closed constructor trees are displayed as VHDL quotations. Reconstructed text is
reparsed and compared with the entire tree before displaying it: comments, spans,
or edited children must never be silently discarded by pretty printing. Open or
noncanonical trees fall back to Lean's ordinary constructor display.

We use expression-aware delaborators here, rather than `app_unexpander`, because
checking the concrete token spans requires inspecting constructor data.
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

end LeanVHDL.VHDLFrontEnd
