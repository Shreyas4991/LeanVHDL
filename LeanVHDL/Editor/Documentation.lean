/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.SourceView

/-!
# Documentation attached to VHDL declarations

A contiguous group of `--!` lines documents the next declaration.
A port may also have an end-of-line description. Grouped declarations
share a comment, but each name has its own signature and jump target.
The original syntax and its byte offsets remain unchanged.
-/

namespace LeanVHDL.Editor

open VHDLFrontEnd ResolvedCore

/-- Documentation for one name in a declaration. -/
structure Symbol where
  /-- Identifier token in the declaring source. -/
  token : CST.Token
  /-- Enclosing design unit or named declarative region. -/
  owner : String
  /-- VHDL header without the body or leading comments. -/
  signature : String
  /-- Consecutive documentation lines with their markers removed. -/
  description : String
  deriving Inhabited

/-- Fence arbitrary VHDL text, including extended identifiers containing backticks. -/
def Symbol.markdown (symbol : Symbol) : String :=
  let name := if symbol.owner.isEmpty then symbol.token.text
    else symbol.owner ++ "." ++ symbol.token.text
  let code := name ++ symbol.signature
  let tickCount := (code.toList.filter (· == '`')).length
  let ticks := String.ofList (List.replicate (tickCount + 1) '`')
  let fence := ticks ++ "``"
  let header := s!"{ticks}{name}{ticks}\n\n{fence}vhdl\n{symbol.signature}\n{fence}"
  if symbol.description.isEmpty then header else header ++ "\n\n" ++ symbol.description

/-- VHDL basic and extended identifiers use different equality rules. -/
def identifier (token : CST.Token) : Bool :=
  token.kind == .identifier || token.kind == .extendedIdentifier

/-- A declaration's identifier list belongs to the outer declaration.
Do not search nested parameters or expressions for a missing name. -/
private def declared (tree : CST.Tree) : List CST.Token :=
  if let some names := View.child? .identifierList tree then
    names.tokens.filter identifier
  else
    ((View.directTokens tree).find? fun t => identifier t || t.kind == .string).toList

/-- Split the trivia before a token. The first line may instead describe the previous port. -/
private def lines (token : CST.Token) : List String :=
  let text := (token.leading.replace "\r\n" "\n").replace "\r" "\n"
  let parts := text.splitOn "\n"
  if token.span.start == token.leading.utf8ByteSize then parts else parts.drop 1

/-- Only immediately preceding full lines count. The final line contains indentation. -/
private def before (token : CST.Token) : String := Id.run do
  let indent :: preceding := (lines token).reverse | return ""
  unless indent.trimAscii.isEmpty do return ""
  let mut result := []
  for line in preceding do
    let text := line.trimAscii.toString
    unless text.startsWith "--!" do break
    result := (text.drop 3).trimAscii.toString :: result
  return String.intercalate "\n" result

/-- A comment after the separator belongs to the preceding interface,
including the final port if it is followed directly by a newline. -/
private def trailing (tree : CST.Tree) : Std.HashMap Nat String := Id.run do
  let mut result := {}
  let mut prev := 0
  let mut last := 0
  for t in tree.tokens do
    let line := ((t.leading.takeWhile fun c => c != '\n' && c != '\r').trimAscii).toString
    if line.startsWith "--!" then
      result := result.insert last (line.drop 3).trimAscii.toString
    last := if t.text == ";" then prev else t.span.stop
    prev := t.span.stop
  return result

/-- Keep the source punctuation, replacing trivia with a single space. -/
private def header (kind : CST.Kind) (ts : List CST.Token) (name : CST.Token) : String := Id.run do
  let mut words := ts
  if [.entityDecl, .architectureBody, .packageDecl, .packageBody, .subprogramBody,
      .componentDecl, .typeDecl].contains kind then
    words := ts.takeWhile (fun t => t.canonical != "is" && t.canonical != "port" && t.canonical != "generic")
  if kind == .interfaceDecl then
    words := name :: ts.dropWhile (·.text != ":")
  let mut text := ""
  for t in words do
    if !text.isEmpty && !t.leading.isEmpty then text := text.push ' '
    text := text ++ t.text
  return text

/-- Key symbols by the analyzer's declaration start and canonical name.
Distinct names in a grouped declaration have the same start. -/
abbrev Symbols := Std.HashMap (Nat × String) Symbol

/-- The parser stores a record's field lists and their subtypes as adjacent
children. The indexer identifies each field by the start of its list. -/
private def recordFields (tree : CST.Tree) (owner : String) (out : Symbols) : Symbols := Id.run do
  let mut out := out
  let lists := View.children .identifierList tree
  for names in lists, subtype in View.children .subtypeIndication tree do
    let some first := names.tokens.head? | continue
    for token in names.tokens.filter identifier do
      let signature := token.text ++ " : " ++ header .subtypeIndication subtype.tokens token
      out := out.insert (first.span.start, token.canonical)
        {token, owner, signature, description := before first}
  return out

/-- Collect declarations even when dependencies needed for analysis are unavailable. -/
private partial def collect (tree : CST.Tree) (owner : String) (comments : Std.HashMap Nat String)
    (out : Symbols) : Symbols := Id.run do
  let some kind := tree.kind? | return out
  if kind == .recordType then return recordFields tree owner out
  let mut owner := owner
  let mut out := out
  if [.entityDecl, .architectureBody, .packageDecl, .packageBody, .componentDecl,
      .subprogramDecl, .subprogramBody, .interfaceDecl, .constantDecl, .signalDecl,
      .variableDecl, .fileDecl, .typeDecl, .subtypeDecl, .aliasDecl, .interfaceType,
      .interfaceSubprogram, .packageInstantiation, .labelledStmt].contains kind then
    let names := declared tree
    let tokens := tree.tokens
    if let some first := tokens.head? then
      let mut doc := before first
      if doc.isEmpty && kind == .interfaceDecl then
        doc := comments.getD (tokens.getLast?.getD first).span.stop ""
      for token in names do
        let signature := if kind == .labelledStmt then token.text ++ " : " ++
            ((tokens.drop 2).head?.map (·.text)).getD ""
          else header kind tokens token
        out := out.insert (first.span.start, token.canonical) {token, owner, signature, description := doc}
      if let some name := names.head? then
        if [.entityDecl, .architectureBody, .packageDecl, .packageBody, .componentDecl,
            .typeDecl, .subprogramDecl, .subprogramBody, .labelledStmt].contains kind then
          owner := if owner.isEmpty then name.text else owner ++ "." ++ name.text
  for child in View.nodes tree do
    out := collect child owner comments out
  return out

/-- Extract documentation from syntax without parsing the source as Lean comments. -/
def symbols (tree : CST.Tree) : Symbols :=
  collect tree "" (trailing tree) {}

end LeanVHDL.Editor
