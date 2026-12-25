/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import Lean

/-!
# VHDL concrete syntax

The concrete syntax tree represents a VHDL file or fragment in source order. Each internal
node identifies a grammar production, and each leaf holds a token with its spelling, leading
whitespace and comments, and source location.

`Tree.source` reconstructs the original text. `Tree.span?` gives later analysis passes the
range to highlight in a diagnostic.
-/

namespace LeanVHDL.VHDLFrontEnd.CST

/-- A span identifies a contiguous region of the VHDL source string. Its endpoints
are zero-based UTF-8 byte offsets, so the half-open interval `[start, stop)`
has length `stop - start` bytes. An empty span marks a position between characters,
such as the end of the source. -/
structure Span where
  /-- Inclusive byte offset where the region begins. The first byte is at offset zero. -/
  start : Nat
  /-- Exclusive byte offset immediately after the region. At EOF this is the source's UTF-8 size. -/
  stop : Nat
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- The lexical category used by the parser to distinguish tokens with similar spellings. -/
inductive TokenKind where
  | identifier | extendedIdentifier | keyword
  | numeric | bitString | string | character | delimiter | eof
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- A lexical unit together with the text needed to reconstruct its part of the source. -/
structure Token where
  /-- Category assigned by the lexer before parsing. -/
  kind : TokenKind
  /-- Original spelling, including any delimiters. The end-of-file token has empty text. -/
  text : String
  /-- Whitespace and comments before this token. The EOF token owns any trailing text. -/
  leading : String
  /-- Source range of `text`, excluding `leading`. The EOF token has an empty span. -/
  span : Span
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Grammar productions, rather than resolved semantic constructs. -/
inductive Kind where
  | designFile | designUnit | declarations | contextClause | libraryClause | useClause
  | contextReference | entityDecl | architectureBody | packageDecl | packageBody
  | packageInstantiation | contextDecl | configurationDecl
  | disconnectionSpec
  | configurationSpec | blockConfiguration | componentConfiguration | bindingIndication | instantiationList
  | identifierList | name | selectedName | appliedName | attributeName
  | externalName | literal | physicalLiteral | expression | unaryExpr | binaryExpr
  | parenthesizedExpr | aggregate | association | associationList | choice
  | range | subtypeIndication | elementResolution | constraint | qualifiedExpr | allocator
  | signature | interfacePackage | interfaceType | interfaceSubprogram
  | genericClause | portClause | interfaceDecl
  | signalDecl | constantDecl | variableDecl | fileDecl | subtypeDecl | typeDecl
  | enumerationType | arrayType | recordType | accessType | physicalType
  | protectedType | rangeType | aliasDecl | attributeDecl | attributeSpec
  | groupTemplate | groupDecl
  | componentDecl | subprogramDecl | subprogramBody | parameterList
  | concurrentStatements | sequentialStatements | signalAssignment
  | variableAssignment | waveform | waveformElement | delayMechanism
  | conditionalWaveform | selectedAssignment | forceAssignment | releaseAssignment
  | processStmt | sensitivityList | ifStmt | elsifBranch | elseBranch
  | caseStmt | caseAlternative | loopStmt | nextStmt | exitStmt | returnStmt
  | waitStmt | assertionStmt | reportStmt | nullStmt | procedureCall
  | instantiation | genericMap | portMap | forGenerate | ifGenerate | caseGenerate
  | blockStmt | labelledStmt
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- A concrete syntax tree with tokens at the leaves and grammar productions at the nodes. -/
inductive Tree where
  | token (value : Token)
  | node (kind : Kind) (children : List Tree)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

namespace Tree

/-- The grammar production at the root, or `none` for an individual token. -/
def kind? : Tree → Option Kind
  | .token _ => none
  | .node k _ => some k

/-- Immediate subtrees in source order. Token leaves have no children. -/
def children : Tree → List Tree
  | .token _ => []
  | .node _ cs => cs

/-- Collect the leaves in source order, including the EOF token when present. -/
def tokens : Tree → List Token
  | .token t => [t]
  | .node _ cs => cs.flatMap tokens

/-- Exact reconstruction, including final whitespace/comments via the EOF token. -/
def source (tree : Tree) : String :=
  String.join (tree.tokens.map fun t => t.leading ++ t.text)

/-- Collect all matching productions in preorder, including the root if it matches. -/
def find (kind : Kind) : Tree → List Tree
  | .token _ => []
  | t@(.node k cs) =>
    (if k == kind then [t] else []) ++ cs.flatMap (find kind)

/-- Cover the first through last non-EOF tokens, including intervening comments and
whitespace. A tree with no such tokens has no source span. -/
def span? (tree : Tree) : Option Span := do
  let ts := tree.tokens.filter (·.kind != .eof)
  return { start := (← ts.head?).span.start, stop := (← ts.getLast?).span.stop }

end Tree

/-- Fold the corresponding Latin-1 letter pairs in IEEE 1076-2008 §15.2.
The multiplication sign at position 215 is outside both letter ranges. -/
def foldBasic (text : String) : String :=
  text.map fun c =>
    let n := c.toNat
    if 192 ≤ n && n ≤ 222 && n != 215 then Char.ofNat (n + 32) else c.toLower

/-- Basic identifiers and keywords compare case-insensitively. Extended ones do not. -/
def Token.canonical (t : Token) : String :=
  match t.kind with
  | .identifier | .keyword => foldBasic t.text
  | _ => t.text

end LeanVHDL.VHDLFrontEnd.CST
