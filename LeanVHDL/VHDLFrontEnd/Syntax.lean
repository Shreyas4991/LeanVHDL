/-
Copyright (c) 2026 CircleanN Authors.
Authors: CircleanN Authors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Parser

/-!
# Lean surface syntax

The bodies below use the VHDL lexer, not Lean's identifier, number, or string
grammar. In particular, VHDL is case-insensitive, apostrophes introduce both
attributes and character literals, and strings escape quotes by doubling them.
The quotation terminator is recognized only outside strings and comments.

String forms are also provided for generated code and sources containing `|]`.
These are frontend quotations, not a Lean encoding of the VHDL execution model.

Named command blocks construct a `CST.Tree` definition without a term quotation:

```
vhdl design where
  entity example is end entity example;
end vhdl
```

The closing `end vhdl` occupies its own line. VHDL endings such as
`end vhdl;`, comments, strings, and extended identifiers do not close a block.
Whitespace between `where` and the closing line belongs to the concrete source.
Use `vhdl_expr`, `vhdl_decl`, `vhdl_seq`, or `vhdl_conc` in place of `vhdl`
for expression, declaration, sequential-statement, or concurrent-statement blocks.
All block forms end with `end vhdl`.
-/

namespace LeanVHDL.VHDLFrontEnd
open Lean Parser

private partial def quotedBody (delimiter : Char) : ParserFn := fun c s =>
  if c.atEnd s.pos then s.mkUnexpectedError "unterminated VHDL quotation"
  else
    let ch := c.get s.pos
    let next := c.next s.pos
    if ch == delimiter then
      if c.get next == delimiter then quotedBody delimiter c (s.setPos (c.next next))
      else s.setPos next
    else quotedBody delimiter c (s.setPos next)

private partial def scanBody (finished : ParserContext → ParserState → Bool)
    (missingEnd : String) : ParserFn := fun c s =>
  if c.atEnd s.pos then s.mkUnexpectedError missingEnd
  else
    let ch := c.get s.pos
    let next := c.next s.pos
    if finished c s then s
    else if ch == '-' && c.get next == '-' then
      scanBody finished missingEnd c (takeUntilFn (· == '\n') c s)
    else if ch == '"' || ch == '\\' then
      let s := quotedBody ch c (s.setPos next)
      if s.hasError then s else scanBody finished missingEnd c s
    else if ch == '\'' && c.get (c.next next) == '\'' then
      scanBody finished missingEnd c (s.setPos (c.next (c.next next)))
    else scanBody finished missingEnd c (s.setPos next)

private def body : ParserFn := scanBody
  (fun c s => c.get s.pos == '|' && c.get (c.next s.pos) == ']')
  "expected '|]' to close VHDL quotation"

private partial def startsLine (c : ParserContext) (pos : String.Pos.Raw) : Bool :=
  if pos == 0 then true
  else
    let previous := c.prev pos
    let ch := c.get previous
    ch == '\n' || ch == '\r' ||
      ((ch == ' ' || ch == '\t') && startsLine c previous)

private def horizontalSpace (ch : Char) : Bool := ch == ' ' || ch == '\t'

private def blockEnd (c : ParserContext) (s : ParserState) : Bool := Id.run do
  if !startsLine c s.pos then return false
  let afterEnd := strAux "end" "" 0 c s
  if afterEnd.hasError then return false
  let afterSpace := takeWhileFn horizontalSpace c afterEnd
  if afterSpace.pos == afterEnd.pos then return false
  let afterVhdl := strAux "vhdl" "" 0 c afterSpace
  if afterVhdl.hasError then return false
  let tail := takeWhileFn horizontalSpace c afterVhdl
  return c.atEnd tail.pos || c.get tail.pos == '\n' || c.get tail.pos == '\r' ||
    (c.get tail.pos == '-' && c.get (c.next tail.pos) == '-')

/-- A raw opener preserves whitespace/comments which Lean tokens normally consume. -/
def sourceOpen (marker : String) : Parser where
  info := symbolInfo marker
  fn := rawFn (strAux marker s!"expected '{marker}'" 0) false

@[combinator_formatter sourceOpen]
def sourceOpen.formatter (_marker : String) : Lean.PrettyPrinter.Formatter :=
  Lean.PrettyPrinter.Formatter.visitAtom .anonymous

@[combinator_parenthesizer sourceOpen]
def sourceOpen.parenthesizer (_marker : String) : Lean.PrettyPrinter.Parenthesizer :=
  Lean.PrettyPrinter.Parenthesizer.visitToken

def designOpen : Parser := sourceOpen "[vhdl|"
def expressionOpen : Parser := sourceOpen "[vhdl_expr|"
def declarationOpen : Parser := sourceOpen "[vhdl_decl|"
def sequentialOpen : Parser := sourceOpen "[vhdl_seq|"
def concurrentOpen : Parser := sourceOpen "[vhdl_conc|"

@[combinator_formatter designOpen, combinator_formatter expressionOpen,
  combinator_formatter declarationOpen, combinator_formatter sequentialOpen,
  combinator_formatter concurrentOpen]
def openFormatter : Lean.PrettyPrinter.Formatter :=
  Lean.PrettyPrinter.Formatter.visitAtom .anonymous

@[combinator_parenthesizer designOpen, combinator_parenthesizer expressionOpen,
  combinator_parenthesizer declarationOpen, combinator_parenthesizer sequentialOpen,
  combinator_parenthesizer concurrentOpen]
def openParenthesizer : Lean.PrettyPrinter.Parenthesizer :=
  Lean.PrettyPrinter.Parenthesizer.visitToken

def sourceBody : Parser where
  fn := rawFn body false

def blockOpen : Parser :=
  let opener := sourceOpen "where"
  { opener with fn := fun c s =>
    let result := opener.fn c s
    if result.hasError || c.atEnd result.pos || (c.get result.pos).isWhitespace ||
        (c.get result.pos == '-' && c.get (c.next result.pos) == '-') then result
    else result.mkUnexpectedError "expected whitespace or a comment after 'where'" }

@[combinator_formatter blockOpen]
def blockOpen.formatter : Lean.PrettyPrinter.Formatter := openFormatter

@[combinator_parenthesizer blockOpen]
def blockOpen.parenthesizer : Lean.PrettyPrinter.Parenthesizer := openParenthesizer

def blockSource : Parser where
  fn := rawFn (scanBody blockEnd "expected 'end vhdl' to close VHDL command block") false

@[combinator_formatter sourceBody, combinator_formatter blockSource]
def sourceBody.formatter : Lean.PrettyPrinter.Formatter := do
  Lean.PrettyPrinter.Formatter.visitAtom .anonymous

@[combinator_parenthesizer sourceBody, combinator_parenthesizer blockSource]
def sourceBody.parenthesizer : Lean.PrettyPrinter.Parenthesizer := do
  Lean.PrettyPrinter.Parenthesizer.visitToken

declare_syntax_cat vhdlSource
declare_syntax_cat vhdlExpression
declare_syntax_cat vhdlDeclaration
declare_syntax_cat vhdlSequential
declare_syntax_cat vhdlConcurrent

syntax (name := sourceSyntax) designOpen sourceBody "|]" : vhdlSource
syntax (name := expressionSyntax) expressionOpen sourceBody "|]" : vhdlExpression
syntax (name := declarationSyntax) declarationOpen sourceBody "|]" : vhdlDeclaration
syntax (name := sequentialSyntax) sequentialOpen sourceBody "|]" : vhdlSequential
syntax (name := concurrentSyntax) concurrentOpen sourceBody "|]" : vhdlConcurrent

syntax (name := designQuote) vhdlSource : term
syntax (name := expressionQuote) vhdlExpression : term
syntax (name := declarationQuote) vhdlDeclaration : term
syntax (name := sequentialQuote) vhdlSequential : term
syntax (name := concurrentQuote) vhdlConcurrent : term

syntax (name := designString) "vhdl% " str : term
syntax (name := expressionString) "vhdl_expr% " str : term
syntax (name := declarationString) "vhdl_decl% " str : term
syntax (name := sequentialString) "vhdl_seq% " str : term
syntax (name := concurrentString) "vhdl_conc% " str : term

/-- Read and parse a VHDL source file while elaborating the containing Lean module. -/
syntax (name := designFile) "vhdl_file% " str : term

/-- A named VHDL design, elaborated as a Lean definition in the current namespace. -/
syntax (name := commandBlock) (docComment)?
  "vhdl " ident blockOpen blockSource "end" "vhdl" : command

syntax (name := expressionBlock) (docComment)?
  "vhdl_expr " ident blockOpen blockSource "end" "vhdl" : command
syntax (name := declarationBlock) (docComment)?
  "vhdl_decl " ident blockOpen blockSource "end" "vhdl" : command
syntax (name := sequentialBlock) (docComment)?
  "vhdl_seq " ident blockOpen blockSource "end" "vhdl" : command
syntax (name := concurrentBlock) (docComment)?
  "vhdl_conc " ident blockOpen blockSource "end" "vhdl" : command

end LeanVHDL.VHDLFrontEnd
