/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Parser.DesignUnits

/-!
# Parsing VHDL source and fragments

The parser builds concrete syntax trees for design files, expressions, declarations and
statements. Lean quotations and file input share the same grammar and source locations.

`parse` selects a grammar entry point from `Fragment` and requires it to consume the entire
input. Name resolution, type checking and elaboration take place in `ResolvedCore`.
-/

namespace LeanVHDL.VHDLFrontEnd

open CST Grammar

/-- The grammar entry point for a complete file or one quoted VHDL fragment. -/
inductive Fragment where
  | design | expression | declaration | sequential | concurrent
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Parse one fragment and preserve any trailing trivia on its EOF token. -/
private def parseFragment (fragment : Fragment) : P Unit := do
  match fragment with
  | .design => designFile
  | .expression => expression
  | .declaration => declaration
  | .sequential => sequential
  | .concurrent => concurrent
  if (← current).kind != .eof then fail "unexpected trailing input"
  let eof ← current
  modify fun s => { s with output := s.output.push (.token eof) }

/-- Parse a complete fragment and reject any trailing input. -/
def parse (fragment : Fragment) (source : String) : Except Diagnostic Tree := do
  let tokens ← lex source
  let (_, state) ← (parseFragment fragment).run { tokens }
  let kind := match fragment with
    | .design => Kind.designFile
    | .expression => .expression
    | .declaration => .declarations
    | .sequential => .sequentialStatements
    | .concurrent => .concurrentStatements
  return .node kind state.output.toList

/-- Parse the contents of a top-level generic map using the same association
grammar as an entity instance. Reject a premature closing parenthesis and
any additional input. -/
def parseGenericActuals (source : String) : Except Diagnostic Tree := do
  let tokens ← lex ("(" ++ source ++ ")")
  let action : P Unit := do
    genericAssociations
    if (← current).kind != .eof then fail "unexpected input after generic map"
  let (_, state) ← action.run {tokens}
  return .node .instantiation [.node .genericMap state.output.toList]

/-- Parse a complete design file and require the end of the source. -/
def parseDesignFile := parse .design

/-- Parse one expression and require the end of the source. -/
def parseExpression := parse .expression

/-- Parse one declarative item and require the end of the source. -/
def parseDeclaration := parse .declaration

/-- Parse one sequential statement and require the end of the source. -/
def parseSequential := parse .sequential

/-- Parse one concurrent statement and require the end of the source. -/
def parseConcurrent := parse .concurrent

end LeanVHDL.VHDLFrontEnd
