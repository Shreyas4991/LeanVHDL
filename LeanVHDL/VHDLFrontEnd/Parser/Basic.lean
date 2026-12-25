/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Lexer

/-!
# Token handling and concrete syntax trees

The grammar reads a token stream and builds a lossless concrete syntax tree.
Each production either opens a node before reading its children or groups a
suffix of the current output after recognizing a construct.
-/

namespace LeanVHDL.VHDLFrontEnd.Grammar

open CST

/-- The input cursor and partially constructed concrete syntax tree. -/
structure ParseState where
  /-- Lexed input, including a final token that owns trailing trivia. -/
  tokens : Array Token
  /-- Zero-based index of the next token. The parser never advances past EOF. -/
  position : Nat := 0
  /-- Children accumulated for the grammar production currently being parsed. -/
  output : Array Tree := #[]

/-- A parser action returns a value and an updated cursor, or a source diagnostic. -/
abbrev P := StateT ParseState (Except Diagnostic)

/-- Inspect the next token without consuming it. -/
def current : P Token := do
  let s ← get
  return s.tokens[s.position]!

/-- Test the canonical spelling of the next token. -/
def isAt (text : String) : P Bool := return (← current).canonical == text

/-- Read the canonical spelling `n` tokens ahead. Past EOF the spelling is empty. -/
def look (n : Nat) : P String := do
  let s ← get
  return (s.tokens[s.position + n]?).map Token.canonical |>.getD ""

/-- Report a syntax error at the first byte of the unexpected token. -/
def fail (message : String) : P α := do
  let t ← current
  throw ({ offset := t.span.start, message := message ++
    (if t.kind == .eof then " at end of source" else s!"; found '{t.text}'") } : Diagnostic)

/-- Append the next token to the current node and advance one position. -/
def take : P Unit := do
  let t ← current
  if t.kind == .eof then fail "unexpected end of source"
  modify fun s => { s with position := s.position + 1, output := s.output.push (.token t) }

/-- Consume a required token or report its expected spelling. -/
def expect (text : String) : P Unit := do
  if !(← isAt text) then fail s!"expected '{text}'"
  take

/-- Consume an optional token and return whether it was present. -/
def accept (text : String) : P Bool := do
  if ← isAt text then take; return true
  return false

/-- Collect the children emitted by `body` in a fresh node, then restore its siblings. -/
def node (kind : Kind) (body : P Unit) : P Unit := do
  let outer := (← get).output
  modify fun s => { s with output := #[] }
  body
  let cs := (← get).output.toList
  modify fun s => { s with output := outer.push (.node kind cs) }

/-- Group the children emitted since `start` once a suffix reveals their syntactic role. -/
def wrap (start : Nat) (kind : Kind) : P Unit := do
  modify fun s => { s with output :=
    (s.output.extract 0 start).push (.node kind (s.output.extract start s.output.size).toList) }

/-- Consume one basic or extended identifier. -/
def identifier : P Unit := do
  let k := (← current).kind
  if k != .identifier && k != .extendedIdentifier then fail "expected identifier"
  take

/-- Collect a comma-separated identifier list, including its separators. -/
def identifiers : P Unit := node .identifierList do
  identifier
  while ← accept "," do identifier

/-- Consume the optional closing identifier of a named construct. -/
def optionalEndName : P Unit := do
  if (← current).kind == .identifier || (← current).kind == .extendedIdentifier then identifier

end LeanVHDL.VHDLFrontEnd.Grammar
