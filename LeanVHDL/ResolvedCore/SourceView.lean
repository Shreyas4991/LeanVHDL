/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Basic

/-!
# Source access for VHDL analysis

The analysis passes use these helpers to read names, tokens and child productions from a
concrete syntax tree. `View.origin` pairs a tree's span with its source file index so that
diagnostics can refer back to the original VHDL.
-/

namespace LeanVHDL.ResolvedCore
open VHDLFrontEnd

def errorAt (origin : Origin) (code : ErrorCode) (message : String) : Result α :=
  .error [{ code, message, origin }]

namespace View

def nodes (tree : CST.Tree) : List CST.Tree := tree.children.filter fun t => t.kind?.isSome
def children (kind : CST.Kind) (tree : CST.Tree) : List CST.Tree :=
  tree.children.filter (fun child => child.kind? == some kind)
def child? (kind : CST.Kind) (tree : CST.Tree) : Option CST.Tree := (children kind tree).head?
def directTokens (tree : CST.Tree) : List CST.Token := tree.children.filterMap fun
  | .token t => some t | _ => none
def text (tree : CST.Tree) : String := String.join (tree.tokens.map (·.canonical))
def hasToken (text : String) (tree : CST.Tree) : Bool :=
  (directTokens tree).any (fun token => token.canonical == text)
def identifiers (tree : CST.Tree) : List Identifier :=
  tree.tokens.filterMap fun token =>
    if token.kind == .identifier || token.kind == .extendedIdentifier then
      some (Identifier.ofToken token)
    else none
def origin (source : Nat) (tree : CST.Tree) : Origin := ⟨source, tree.span?⟩

def required (source : Nat) (kind : CST.Kind) (tree : CST.Tree) : Result CST.Tree :=
  match child? kind tree with
  | some child => .ok child
  | none => errorAt (origin source tree) .unsupported s!"expected {repr kind}"

def firstIdentifier (source : Nat) (tree : CST.Tree) : Result Identifier :=
  match (directTokens tree).find? (fun t => t.kind == .identifier || t.kind == .extendedIdentifier) with
  | some token => .ok (Identifier.ofToken token)
  | none => errorAt (origin source tree) .unsupported "expected a declared identifier"

def checkEndName (source : Nat) (name : Identifier) (tree : CST.Tree) : Result Unit := do
  let reversed := (directTokens tree).reverse
  match reversed with
  | _semicolon :: token :: _ =>
    if token.kind == .identifier || token.kind == .extendedIdentifier then
      if (Identifier.ofToken token).key != name.key then
        errorAt (origin source (.token token)) .invalidBinding
          s!"end name '{token.text}' does not match '{name.spelling}'"
  | _ => pure ()

end View

end LeanVHDL.ResolvedCore
