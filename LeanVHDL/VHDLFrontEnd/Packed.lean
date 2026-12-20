/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.VHDLFrontEnd.CST

/-!
# Compact syntax trees for large VHDL quotations

Large package bodies can contain tens of thousands of tokens. A constructor expression
for every list cell can exceed Lean's recursion limit. The quotation elaborator instead
stores the source once and records the parsed tree in postorder. Rebuilding the tree
requires only a stack and source slices, with no lexer or parser at runtime.

Each token record contains its kind index and two byte offsets. Each node record
contains its kind index and child count. The two tables store the actual constructors,
so the records need no fixed numbering of grammar productions across LeanVHDL versions.
-/

namespace LeanVHDL.VHDLFrontEnd.CST

/-- The data needed to rebuild a parsed VHDL quotation. -/
structure Packed where
  /-- Original source, including leading and trailing trivia. -/
  source : String
  /-- Token constructors indexed by their local constructor numbers. -/
  tokens : Array TokenKind := #[]
  /-- Grammar productions indexed by their local constructor numbers. -/
  nodes : Array Kind := #[]
  /-- One space-separated record per line, children before their parent. -/
  records : String := ""
  deriving Lean.ToExpr

namespace Packed

/-- Fill unused slots with a placeholder until the corresponding kind occurs. -/
private def remember [Inhabited α] (table : Array α) (index : Nat) (kind : α) : Array α := Id.run do
  let mut result := table
  while result.size ≤ index do
    result := result.push default
  return result.set! index kind

/-- Emit leaves in source order and close each production after its last child. -/
private def emit (tree : Tree) (data : Packed) : Packed :=
  match tree with
  | .token t =>
    let k := t.kind.ctorIdx
    {data with
      tokens := remember data.tokens k t.kind
      records := data.records ++ s!"{k} {t.span.start} {t.span.stop}\n"}
  | .node kind children =>
    let data := children.foldl (fun acc child => emit child acc) data
    let k := kind.ctorIdx
    {data with
      nodes := remember data.nodes k kind
      records := data.records ++ s!"{k} {children.length}\n"}

/-- Pack a syntax tree and its original text for use in a Lean expression. -/
def encode (source : String) (tree : Tree) : Packed :=
  emit tree {source}

/-- Rebuild the syntax tree. The gap between adjacent token spans is the leading
trivia of the later token. The EOF token owns any remaining text. -/
def decode? (data : Packed) : Option Tree := do
  let mut stack : List Tree := []
  let mut pos := 0
  for line in data.records.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn " " with
    | [kind, start, stop] =>
      let kind ← data.tokens[← kind.toNat?]?
      let start ← start.toNat?
      let stop ← stop.toNat?
      guard (pos ≤ start && start ≤ stop && stop ≤ data.source.utf8ByteSize)
      let leading := String.Pos.Raw.extract data.source ⟨pos⟩ ⟨start⟩
      let text := String.Pos.Raw.extract data.source ⟨start⟩ ⟨stop⟩
      stack := .token {kind, text, leading, span := {start, stop}} :: stack
      pos := stop
    | [kind, count] =>
      let kind ← data.nodes[← kind.toNat?]?
      let count ← count.toNat?
      let (children, rest) := stack.splitAt count
      guard (children.length == count)
      stack := .node kind children.reverse :: rest
    | _ => return ← none
  let [tree] := stack | none
  guard (pos == data.source.utf8ByteSize)
  return tree

/-- Load a quotation whose decoding the elaborator has already checked against the
original parser result. -/
def toTree (data : Packed) : Tree :=
  match data.decode? with
  | some tree => tree
  | none => panic! "invalid packed VHDL quotation"

end Packed

end LeanVHDL.VHDLFrontEnd.CST
