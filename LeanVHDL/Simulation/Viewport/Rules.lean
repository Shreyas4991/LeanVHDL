/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Model
import LeanVHDL.VHDLFrontEnd.Lexer

/-!
# Access to objects declared inside protection envelopes

A viewport restricts operations outside the envelope that declares its object.
The checker resolves the qualified name against indexed design units and checks
the origin of each access against the expanded region. Different instances
of a declaration share its policy. Unrelated declarations can have identical
spellings without sharing permissions.
-/

namespace LeanVHDL.Simulation.Viewport

open ResolvedCore VHDLFrontEnd CST

/-- A policy and the interval it covers in the fully expanded source. -/
structure Rule where
  /-- Index in the list of files submitted for protected simulation. -/
  source : Nat
  /-- UTF-8 byte interval after expanding all nested envelopes. -/
  span : Span
  /-- The qualified name with the library prefix omitted (§24.1.2.23). -/
  name : String
  /-- External operations allowed by the author, in uppercase. -/
  access : String

/-- Keep extended identifiers intact and fold only basic identifiers.
Comments, whitespace and directives cannot separate parts of a DefName. -/
private def canonical (name : String) : Option String := do
  let .ok tokens := lex name | none
  guard (tokens.all fun t => t.leading.isEmpty)
  return String.join (tokens.toList.map (·.canonical))

/-- The policy applies only to definitions in this part of this source. -/
private def covers (rule : Rule) (source : Nat) (span : Span) : Bool :=
  rule.source == source && rule.span.start ≤ span.start && span.stop ≤ rule.span.stop

/-- A secondary unit adds a colon and the architecture name or BODY. -/
private def unitName (lib : Semantic.Library) (unit : Units.IndexedUnit) : String :=
  let name := fun id : DeclId => lib.names.declarations[id.index]!.name.simpleName
  match unit.primary with
  | none => name unit.declaration
  | some primary => name primary ++ ":" ++
      (if unit.kind == .packageBody then "body" else name unit.declaration)

/-- A name is relative to its containing unit. Walking through the owner
of each scope also covers labels and overloaded subprograms. -/
private def definition (lib : Semantic.Library) (d : Names.Declaration) : Option String := do
  let mut path := d.name.simpleName
  let mut current := d.scope
  for _ in [:lib.names.scopes.size] do
    if let some unit := lib.index.units.find? (·.scope == current) then
      return unitName lib unit ++ "." ++ path
    let parent ← lib.names.scopes[current.index]!.parent
    let owner ← lib.names.scopes[parent.index]!.declarations.find? fun id =>
      lib.names.declarations[id.index]!.memberScope == some current
    path := lib.names.declarations[owner.index]!.name.simpleName ++ "." ++ path
    current := parent
  none

/-- All access decisions refer to declarations in this one analyzed library. -/
structure Policy where
  /-- The same symbol table used to bind expressions and formal parameters. -/
  lib : Semantic.Library
  /-- Each rule covers every matching declaration in its own envelope. -/
  rules : List (DeclId × Rule) := []

/-- Locate all matching declarations, including homographs in separate
subprograms. A missing target or a conflicting nested policy denies the run. -/
def bindRules (lib : Semantic.Library) (rules : Array Rule) : Option Policy := do
  let mut bindings : List (DeclId × Rule) := []
  for rule in rules do
    let path ← canonical rule.name
    let mut found := false
    for d in lib.names.declarations, i in [:lib.names.declarations.size] do
      if !d.origin.span.any (covers rule d.origin.source) then continue
      let some (.object _) := lib.bindings[i]?.join | continue
      if definition lib d != some path then continue
      let id : DeclId := ⟨i⟩
      guard (!bindings.any fun (key, r) => key == id && r.access != rule.access)
      bindings := (id, rule) :: bindings
      found := true
    guard found
  return {lib, rules := bindings}

/-- The mode is that of an *actual* argument. IN reads it, OUT updates
it and bidirectional uses require both permissions. -/
def Policy.reference (p : Policy) (id : DeclId) (origin : Origin) (mode : PortMode) : Bool :=
  p.rules.all fun (target, rule) =>
    target != id || origin.span.any (covers rule origin.source) || rule.access == "RW" ||
    (rule.access == "R" && mode == .in_) || (rule.access == "W" && mode == .out)

end LeanVHDL.Simulation.Viewport
