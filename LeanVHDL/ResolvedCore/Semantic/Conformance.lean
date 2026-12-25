/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.ResolvedCore.Semantic.Model
import LeanVHDL.ResolvedCore.Resolve

/-!
# Lexical conformance of repeated declarations

A subprogram body repeats its specification. A deferred constant repeats
its subtype indication. Both comparisons preserve the written structure,
including grouping and explicit modes. Numeric literals may change spelling
and a name may acquire a package prefix when it still denotes the same
declaration (IEEE 1076-2008 §4.10).
-/

namespace LeanVHDL.ResolvedCore.Semantic.Conformance

open VHDLFrontEnd

/-- The suffix and its meaning survive expansion. Other lexical elements
retain their original boundaries, so folding a whole expression is impossible. -/
private inductive Element where
  | spelling (token : String)
  | number (value : Rat)
  | name (suffix : String) (declaration : DeclId)
  deriving BEq

/-- Follow package and library prefixes. Stop at an object so a record
field selection is still compared as a separate suffix. -/
private def expanded (env : Names.Environment) (point : Names.Point)
    (first : CST.Token) (rest : List CST.Token) : Option (Element × List CST.Token) := do
  let [head] ← (env.lookup point (Names.Designator.ofToken first)).toOption | none
  let mut id := head
  let mut suffix := first.canonical
  let mut remaining := rest
  for _ in [:rest.length / 2] do
    let dot :: part :: tail := remaining | break
    if dot.text != "." then break
    let some owner := env.declarations[id.index]? | break
    unless owner.kind == .package_ || owner.kind == .library do break
    let some [member] := (env.selectMember id (Names.Designator.ofToken part)).toOption | break
    id := member
    suffix := part.canonical
    remaining := tail
  return (.name suffix id, remaining)

/-- Normalize literals and uniquely visible names at their own source
positions. A later declaration cannot retroactively change the first site. -/
private def elements (env : Names.Environment) (point : Names.Point)
    (tree : CST.Tree) : List Element := Id.run do
  let mut result := []
  let mut tokens := tree.tokens
  for _ in [:tokens.length] do
    let token :: tail := tokens | break
    tokens := tail
    if token.kind == .numeric then
      if let some (n, d) := numericRatio? token.text then
        result := .number (Rat.ofInt n / Rat.ofInt d) :: result
        continue
    if token.kind == .identifier || token.kind == .extendedIdentifier then
      if let some (name, rest) := expanded env point token tail then
        result := name :: result
        tokens := rest
        continue
    result := .spelling token.canonical :: result
  return result.reverse

/-- Compare the two written subtype indications of a deferred constant. -/
def indications (env : Names.Environment) (left right : Units.DeclarationSite)
    (declared definition : CST.Tree) : Bool :=
  elements env left.visibleAt declared == elements env right.visibleAt definition

/-- The identifiers introduce new declarations. Only the subtype and
default expression refer to the enclosing environment. -/
private def parameters (env : Names.Environment) (site : Units.DeclarationSite) :=
  (View.children .parameterList site.tree).flatMap fun params =>
    (View.children .interfaceDecl params).map fun item =>
      let identifiers := (View.child? .identifierList item).map View.text
      let compareChild := fun kind => (View.child? kind item).map (elements env site.visibleAt)
      (identifiers, (View.directTokens item).map (·.canonical),
        compareChild .subtypeIndication, compareChild .expression)

/-- An overload profile uses base types. Completion also checks the
declared result mark and the parameter syntax, including default values. -/
def specifications (env : Names.Environment) (left right : Units.DeclarationSite)
    (spec body : Callable) : Bool :=
  spec.pure_ == body.pure_ && spec.result == body.result &&
    parameters env left == parameters env right &&
    (spec.parameters.zip body.parameters).all fun (a,b) =>
      a.name.map Names.Designator.key == b.name.map Names.Designator.key &&
      a.class_ == b.class_ && a.mode == b.mode && a.subtype == b.subtype

end LeanVHDL.ResolvedCore.Semantic.Conformance
