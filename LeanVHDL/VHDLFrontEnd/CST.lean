/-
Copyright (c) 2026 CircleanN Authors.
Authors: CircleanN Authors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import Lean

/-!
# VHDL concrete syntax

The frontend preserves lexical spelling, punctuation, comments, and UTF-8 byte
offsets. Grammar nodes contain their children in source order; tokens occur
exactly once. This is a concrete tree, not an elaborated or synthesized design.

The agreed backend is a typed categorical circuit language: composition,
parallel composition, explicit wiring, primitive instances, and checked feedback.
Its timing interpretation will be a relation on continuous-time port histories,
with named delay parameters and joint primitive contracts. Source `after` clauses
are retained here and are not silently interpreted as implementation assumptions.

VHDL analysis (names, types, binding, and staticness) and categorical lowering are
separate future passes. Lean quotation elaboration only constructs this CST.
-/

namespace LeanVHDL.VHDLFrontEnd.CST

structure Span where
  start : Nat
  stop : Nat
  deriving Repr, BEq, Inhabited, Lean.ToExpr

inductive TokenKind where
  | identifier | extendedIdentifier | keyword
  | numeric | bitString | string | character | delimiter | eof
  deriving Repr, BEq, Inhabited, Lean.ToExpr

structure Token where
  kind : TokenKind
  text : String
  leading : String
  span : Span
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Grammar productions, rather than resolved semantic constructs. -/
inductive Kind where
  | designFile | designUnit | declarations | contextClause | libraryClause | useClause
  | contextReference | entityDecl | architectureBody | packageDecl | packageBody
  | packageInstantiation | contextDecl | configurationDecl
  | configurationSpec | blockConfiguration | componentConfiguration | bindingIndication | instantiationList
  | identifierList | name | selectedName | appliedName | attributeName
  | externalName | literal | physicalLiteral | expression | unaryExpr | binaryExpr
  | parenthesizedExpr | aggregate | association | associationList | choice
  | range | subtypeIndication | constraint | qualifiedExpr | allocator
  | genericClause | portClause | interfaceDecl
  | signalDecl | constantDecl | variableDecl | fileDecl | subtypeDecl | typeDecl
  | enumerationType | arrayType | recordType | accessType | physicalType
  | protectedType | rangeType | aliasDecl | attributeDecl | attributeSpec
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

inductive Tree where
  | token (value : Token)
  | node (kind : Kind) (children : List Tree)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

namespace Tree

def kind? : Tree → Option Kind
  | .token _ => none
  | .node k _ => some k

def children : Tree → List Tree
  | .token _ => []
  | .node _ cs => cs

def tokens : Tree → List Token
  | .token t => [t]
  | .node _ cs => cs.flatMap tokens

/-- Exact reconstruction, including final whitespace/comments via the EOF token. -/
def source (tree : Tree) : String :=
  String.join (tree.tokens.map fun t => t.leading ++ t.text)

def find (kind : Kind) : Tree → List Tree
  | .token _ => []
  | t@(.node k cs) =>
    (if k == kind then [t] else []) ++ cs.flatMap (find kind)

def span? (tree : Tree) : Option Span := do
  let ts := tree.tokens.filter (·.kind != .eof)
  return { start := (← ts.head?).span.start, stop := (← ts.getLast?).span.stop }

end Tree

/-- Basic identifiers and keywords compare case-insensitively. Extended ones do not. -/
def Token.canonical (t : Token) : String :=
  match t.kind with
  | .identifier | .keyword => t.text.toLower
  | _ => t.text

end LeanVHDL.VHDLFrontEnd.CST
