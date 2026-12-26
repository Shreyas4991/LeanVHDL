/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Names

/-!
# Source libraries and declaration regions

`Units.Index` organizes the units, scopes, declaration sites and dependencies collected from
VHDL source files. A region records the lexical context in which its declarations and
statements will be analyzed.

`Index.validate` checks the links between these records. `Index.pending` identifies overload
profiles, generic package bindings and bodies that still need analysis.
-/

namespace LeanVHDL.ResolvedCore.Units
open VHDLFrontEnd

inductive Kind where
  | entity | architecture | package_ | packageBody | packageInstance | context_ | configuration
  deriving Repr, BEq, Inhabited, Hashable

def Kind.secondary : Kind → Bool
  | .architecture | .packageBody => true
  | _ => false

structure Library where
  name : Identifier
  declaration : DeclId
  scope : ScopeId
  deriving Repr, BEq, Inhabited

structure DeclarationSite where
  declaration : DeclId
  tree : CST.Tree
  /-- Lookup before the whole declaration, including all names in a grouped declaration. -/
  visibleAt : Names.Point
  completion : Bool := false
  deriving Repr, Inhabited

structure Region where
  scope : ScopeId
  tree : CST.Tree
  /-- Exact point at the beginning of this region's statements, if it has any. -/
  statementsAt : Option Names.Point := none
  deriving Repr, Inhabited

structure IndexedUnit where
  kind : Kind
  library : DeclId
  declaration : DeclId
  /-- Entity for an architecture; package declaration for a package body. -/
  primary : Option DeclId := none
  scope : ScopeId
  contextScope : ScopeId
  /-- Prerequisite library units in the index or built-in package interfaces. -/
  dependencies : List DeclId := []
  tree : CST.Tree
  context : CST.Tree
  origin : Origin
  deriving Repr, Inhabited

inductive ImplicitLayout where
  | same | comparison | exponent | integerLeft | integerRight | realLeft | realRight
  | ratio | elementLeft | elementRight | elementPair
  /-- The left operand is the array and the right operand is an INTEGER distance. -/
  | shift
  /-- One array operand, returning a single element. -/
  | reduction
  /-- MINIMUM or MAXIMUM on two scalars, two discrete arrays, or one
  scalar-element array whose reduction returns the element type. -/
  | extremum
  /-- Matching relations return BIT or STD_ULOGIC, including for array equality. -/
  | matching
  /-- The condition conversion from STANDARD.BIT to BOOLEAN. -/
  | condition
  /-- The impure ENDFILE function declared implicitly for a file type. -/
  | endfile
  /-- An operation on the file type named by the owner. -/
  | fileProcedure
  /-- Access types declare a procedure taking their variable in mode INOUT. -/
  | deallocate
  /-- The implicit conversion from a scalar or character array to STRING. -/
  | toString
  /-- STANDARD.REAL with a number of fractional digits. -/
  | toStringDigits
  /-- STANDARD.REAL with a conversion specification. -/
  | toStringFormat
  /-- STANDARD.TIME with the physical unit for the result. -/
  | toStringUnit
  deriving Repr, BEq, Inhabited

structure ImplicitOperator where
  declaration : DeclId
  owner : DeclId
  operator : String
  arity : Nat
  layout : ImplicitLayout
  deriving Repr, BEq, Inhabited

/-- The exact visibility point of a specification that decorates existing
declarations without introducing a name of its own. -/
structure AttributeSite where
  /-- Declaration region and ordinal before the specification. -/
  visibleAt : Names.Point
  /-- Attribute designator, entity list, class and expression. -/
  tree : CST.Tree
  /-- Source file containing the specification. -/
  source : Nat
  deriving Repr, Inhabited

/-- A specification and the visibility point at which its names must be resolved. -/
structure SpecificationSite where
  /-- Enclosing declarative region. -/
  scope : ScopeId
  /-- Syntax of the configuration or disconnection specification. -/
  tree : CST.Tree
  /-- Visibility before any later declarations in this region. -/
  visibleAt : Names.Point
  /-- Source file containing the specification. -/
  source : Nat
  deriving Repr, Inhabited

/-- A generic package reference awaiting specialization. The declaration site
retains the source map, including the box and default forms of formal packages. -/
structure PackageLink where
  /-- Library unit containing the reference, or the instance itself for a primary unit. -/
  owner : DeclId
  /-- Instance or interface package declaration with its own member scope. -/
  declaration : DeclId
  /-- Generic package declaration selected by the name following `new`. -/
  template : DeclId
  /-- True once this instance has its own declarations or a bound package view. -/
  specialized : Bool := false
  deriving Repr, BEq, Inhabited

/-- Syntax supplied for one generic, with visibility fixed at its point of association. -/
structure GenericActual where
  /-- The formal declaration in a fresh instance scope. -/
  declaration : DeclId
  /-- Caller visibility for explicit arguments, template visibility for defaults. -/
  point : Names.Point
  /-- Expression or name to check against the formal. -/
  tree : CST.Tree
  deriving Repr, Inhabited

/-- An instantiation whose nonobject generics require fresh type identities. -/
structure EntityBinding where
  /-- Caller region, distinguishing repeated elaborations of the same syntax. -/
  scope : ScopeId
  /-- Instantiation node in the caller's concurrent statements. -/
  tree : CST.Tree
  /-- Original entity chosen before a private interface was created. -/
  original : DeclId
  /-- Private entity declaration with its own ports and architecture scopes. -/
  entity : DeclId
  /-- Private component interface, when the caller uses a component declaration. -/
  component : Option DeclId := none
  /-- Source binding indication, whose names are interpreted in the
  concrete component scope after the generic association. -/
  indication : Option CST.Tree := none
  /-- Component configuration selecting this candidate, absent for the primary binding. -/
  configuredAt : Option Origin := none
  /-- Entity generic map with nonobject bindings already applied. -/
  entityMap : Option CST.Tree := none
  /-- Only object associations remain for ordinary elaboration. -/
  objectMap : CST.Tree
  deriving Repr, Inhabited

/-- A constrained package map compares two bindings in the elaboration
environment of the instantiation, which can differ between siblings. -/
structure GenericCheck where
  /-- Region that supplies the generic values for this comparison. -/
  scope : ScopeId
  /-- Binding specified by the formal interface package. -/
  required : DeclId
  /-- Corresponding binding in the supplied package instance. -/
  supplied : DeclId
  deriving Repr, Inhabited

/-- A top-level map supplies the associations that would otherwise come
from an enclosing entity instance. Names use the entity context clause. -/
structure RootMap where
  /-- Library containing the top-level entity. -/
  library : String := "work"
  /-- Entity designator, before architecture selection. -/
  entity : String
  /-- Association list without its outer parentheses. -/
  actuals : String
  deriving Repr, Inhabited

/-- A package declared in an outer specification can have its body in
the outer body. The latter supplies the lexical context and execution order. -/
structure NestedBody where
  /-- Declaration owning the public members. -/
  declaration : DeclId
  /-- Lexical point just before the nested body. -/
  site : Names.Point
  /-- An instance elaborates its own completion immediately after its specification. -/
  specialized : Bool := false
  /-- Private scope opened for the completion. -/
  scope : ScopeId
  deriving Repr, Inhabited

structure Index where
  /-- Synthetic caller and source index for an explicit top-level map. -/
  rootSite : Option (ScopeId × Nat) := none
  /-- Specialized entities keyed by the direct instantiation site. -/
  entityBindings : Array EntityBinding := #[]
  /-- Unspecialized entities cannot be selected as executable roots. -/
  templates : List DeclId := []
  /-- Generic subprogram specifications with a conforming body. The body
  has a separate scope with fresh abstract interface types. -/
  completedTemplates : List DeclId := []
  /-- Instance bindings, keyed by fresh declaration identities. -/
  actuals : Array GenericActual := #[]
  /-- Pairs of required and supplied generics for constrained package formals. -/
  genericChecks : Array GenericCheck := #[]
  sources : Array SourceFile
  names : Names.Environment
  libraries : Array Library := #[]
  units : Array IndexedUnit := #[]
  declarations : Array DeclarationSite := #[]
  regions : Array Region := #[]
  /-- Completions whose declaration and body occur in separate enclosing scopes. -/
  nestedBodies : Array NestedBody := #[]
  /-- Each protected type has exactly one private implementation scope. -/
  protectedBodies : List (DeclId × ScopeId) := []
  implicitOperators : Array ImplicitOperator := #[]
  configurationSites : Array SpecificationSite := #[]
  /-- Guarded signal disconnection specifications in declaration order. -/
  disconnectionSites : Array SpecificationSite := #[]
  /-- User-defined attribute specifications in source order within each scope. -/
  attributeSites : Array AttributeSite := #[]
  /-- Uninstantiated interfaces and instances, in dependency order. -/
  packageLinks : Array PackageLink := #[]
  /-- Interfaces supplied by the initial prelude; no source bodies are implied. -/
  externalPackages : List DeclId := []
  deriving Repr, Inhabited

/-- Find the specification belonging to a body. Ordinary bodies have their
specification as an ancestor, possibly across a context clause. A nested
completion instead records the link separately from lexical visibility. -/
def Index.packageSpecification? (index : Index) (scope : ScopeId) : Option ScopeId := do
  let body ← index.names.scopes[scope.index]?
  guard (body.kind == .packageBody)
  if let some nested := index.nestedBodies.find? (·.scope == scope) then
    return ← (← index.names.declarations[nested.declaration.index]?).memberScope
  let parent ← body.parent
  let region ← index.names.scopes[parent.index]?
  if region.kind == .context_ then region.parent else some parent

/-- A generic package template has a scope for checking its own declarations.
Only instances or formal package views export those declarations to clients. -/
def Index.packageVisible (index : Index) (id : DeclId) (fromScope : ScopeId) : Bool := Id.run do
  let some decl := index.names.declarations[id.index]? | return false
  if decl.kind != .package_ then return true
  let some site := index.declarations.find? (·.declaration == id) | return true
  if site.tree.kind? != some .packageDecl || !site.tree.children.any (·.kind? == some .genericClause) ||
      site.tree.children.any (·.kind? == some .genericMap) then return true
  let mut current := some fromScope
  for _ in [:index.names.scopes.size] do
    let some scope := current | break
    if decl.memberScope == some scope then return true
    current := index.names.scopes[scope.index]?.bind (·.parent)
  return false

/-- Type-dependent work is not confused with successful declaration indexing. -/
inductive AnalysisTask where
  | overloadProfile (declaration : DeclId)
  /-- Check the generic map and provide instance-specific declarations. -/
  | specializePackage (link : PackageLink)
  | unitBody (unit : UnitId)
  deriving Repr, BEq, Inhabited

def Index.pending (index : Index) : List AnalysisTask :=
  (index.names.declarations.toList.zipIdx.filterMap fun (decl, id) =>
    if decl.signature == .pending then some (.overloadProfile ⟨id⟩) else none) ++
  ((index.packageLinks.toList.filter (!·.specialized)).map AnalysisTask.specializePackage) ++
  (List.range index.units.size).map (fun id => .unitBody ⟨id⟩)

private def require (condition : Bool) (message : String) : Result Unit :=
  if condition then .ok () else .error [{code := .invalidCore, message, origin := {}}]

/-- Check the half-open byte interval against precomputed UTF-8 source lengths. -/
private def checkOrigin (lengths : Array Nat) (origin : Origin) : Result Unit := do
  require (origin.source < lengths.size) "invalid source in declaration index"
  if let some span := origin.span then
    require (span.start ≤ span.stop && span.stop ≤ lengths[origin.source]!)
      "invalid source span in declaration index"

/-- Structural integrity only; pending type and body work remains explicit. -/
def Index.validate (index : Index) : Result Unit := do
  index.names.validate
  let lengths := index.sources.map (·.tree.source.utf8ByteSize)
  let getScope (id : ScopeId) : Result Names.Scope :=
    match index.names.scopes[id.index]? with
    | some scope => .ok scope
    | none => .error [{code := .invalidCore, message := "invalid indexed region", origin := {}}]
  require ((index.units.toList.map (·.declaration)).eraseDups.length == index.units.size) "duplicate indexed units"
  for nested in index.nestedBodies do
    let decl ← index.names.getDeclaration nested.declaration
    let body ← getScope nested.scope
    let context ← getScope (body.parent.getD ⟨0⟩)
    let ownerOK := if nested.specialized then
        index.packageLinks.any fun link => link.declaration == nested.declaration &&
          index.nestedBodies.any (fun b => b.declaration == link.template && b.site == nested.site)
      else decl.ordinal < nested.site.before && index.packageSpecification? nested.site.scope == some decl.scope
    require (decl.kind == .package_ && decl.memberScope.isSome && body.kind == .packageBody &&
      context.kind == .context_ && context.parent == some nested.site.scope &&
      context.parentLimit.getD context.parentBefore == nested.site.before && ownerOK)
      "invalid nested package completion"
  for attr in index.attributeSites do
    discard (getScope attr.visibleAt.scope)
    require (attr.tree.kind? == some .attributeDecl && attr.visibleAt.before ≤ index.names.nextOrdinal)
      "invalid attribute specification site"
    checkOrigin lengths {source := attr.source, span := attr.tree.span?}
  for library in index.libraries do
    let declaration ← index.names.getDeclaration library.declaration
    require (declaration.kind == .library && declaration.name.key == (Names.Designator.identifier library.name).key &&
      declaration.memberScope == some library.scope) "invalid library declaration"
  let mut available := index.externalPackages
  for unit in index.units do
    checkOrigin lengths unit.origin
    let declaration ← index.names.getDeclaration unit.declaration
    let library ← index.names.getDeclaration unit.library
    require (library.kind == .library && index.libraries.any (·.declaration == unit.library)) "unit has no logical library"
    let expectedKind := match unit.kind with
      | .entity => Names.DeclKind.entity | .architecture => .architecture
      | .package_ | .packageInstance => .package_ | .packageBody => .packageBody
      | .context_ => .context_ | .configuration => .configuration
    require (declaration.kind == expectedKind) "unit declaration kind mismatch"
    let expectedScope := match unit.kind with
      | .entity => Names.ScopeKind.entity | .architecture => .architecture
      | .package_ | .packageInstance => .package_ | .packageBody => .packageBody
      | .context_ => .context_ | .configuration => .configuration
    require ((← getScope unit.scope).kind == expectedScope) "unit region kind mismatch"
    require (index.regions.any (·.scope == unit.scope)) "unit has no indexed region"
    require (declaration.memberScope == some unit.scope) "unit/member region mismatch"
    require ((← getScope unit.scope).parent == some unit.contextScope) "unit/context region mismatch"
    let expectedParent ← match unit.primary with
      | none => pure (⟨0⟩ : ScopeId)
      | some primary => do
        let some owner := index.units.find? (·.declaration == primary)
          | require false "secondary unit has no indexed primary"; pure ⟨0⟩
        require (owner.library == unit.library) "secondary unit crosses libraries"
        require ((unit.kind == .architecture && owner.kind == .entity) ||
          (unit.kind == .packageBody && owner.kind == .package_)) "wrong primary unit kind"
        pure owner.scope
    require ((← getScope unit.contextScope).parent == some expectedParent) "wrong lexical parent for unit context"
    require (unit.kind.secondary == unit.primary.isSome) "primary/secondary unit classification mismatch"
    for dependency in unit.dependencies do
      require (available.contains dependency) "unit dependency missing or out of order"
    if let some primary := unit.primary then
      require (unit.dependencies.contains primary) "missing primary dependency"
    available := unit.declaration :: available
  for link in index.packageLinks do
    let separate := index.units.any (·.declaration == link.template)
    require (index.units.any fun u => u.declaration == link.owner &&
      (!separate || u.dependencies.contains link.template)) "missing generic package dependency"
    require (index.declarations.any fun site => site.declaration == link.template &&
      site.tree.kind? == some .packageDecl &&
      site.tree.children.any (·.kind? == some .genericClause)) "invalid generic package template"
    let instanceDecl ← index.names.getDeclaration link.declaration
    require (instanceDecl.kind == .package_ && instanceDecl.memberScope.isSome)
      "invalid generic package declaration"
    require (index.declarations.any fun site => site.declaration == link.declaration &&
      [some .packageInstantiation, some .interfacePackage].contains site.tree.kind?)
      "missing package map source"
  for binding in index.entityBindings do
    discard (getScope binding.scope)
    require (index.units.any fun u => u.kind == .entity && u.declaration == binding.entity)
      "missing specialized entity"
  for ⟨scope, required, supplied⟩ in index.genericChecks do
    discard (getScope scope)
    require (index.actuals.any (·.declaration == required) &&
      index.actuals.any (·.declaration == supplied)) "unbound interface package generic"
  for actual in index.actuals do
    discard (index.names.getDeclaration actual.declaration)
    discard (getScope actual.point.scope)
    require (actual.point.before ≤ index.names.nextOrdinal) "invalid generic visibility point"
  for site in index.declarations do
    let declaration ← index.names.getDeclaration site.declaration
    if site.tree.kind? == some .packageInstantiation || site.tree.kind? == some .interfacePackage then
      require ((index.packageLinks.filter (·.declaration == site.declaration)).size == 1)
        "expected one generic package link"
    checkOrigin lengths declaration.origin
    require (site.visibleAt.scope == declaration.scope && (site.completion || site.visibleAt.before ≤ declaration.ordinal))
      "invalid visibility point for declaration initializer"
  for region in index.regions do
    let _ ← getScope region.scope
    if let some point := region.statementsAt then
      require (point.scope == region.scope && point.before ≤ index.names.nextOrdinal) "invalid statement visibility point"
  for site in index.configurationSites do
    let _ ← getScope site.scope
    require (site.visibleAt.scope == site.scope && site.visibleAt.before ≤ index.names.nextOrdinal) "invalid configuration visibility point"
    require (site.tree.kind? == some .configurationSpec) "invalid configuration specification source"
    checkOrigin lengths {source := site.source, span := site.tree.span?}
  for site in index.disconnectionSites do
    let _ ← getScope site.scope
    require (site.visibleAt.scope == site.scope && site.visibleAt.before ≤ index.names.nextOrdinal)
      "invalid disconnection visibility point"
    require (site.tree.kind? == some .disconnectionSpec) "invalid disconnection specification source"
    checkOrigin lengths {source := site.source, span := site.tree.span?}
  for implicitOp in index.implicitOperators do
    let declaration ← index.names.getDeclaration implicitOp.declaration
    let owner ← index.names.getDeclaration implicitOp.owner
    let expected := if [.deallocate, .fileProcedure].contains implicitOp.layout then Names.DeclKind.procedure else .function_
    require (declaration.kind == expected && owner.kind == .type_ && declaration.scope == owner.scope)
      "invalid implicit operator owner"
  for package in index.externalPackages do
    let declaration ← index.names.getDeclaration package
    require (declaration.kind == .package_ && declaration.memberScope.isSome &&
      !index.units.any (·.declaration == package)) "external package is not an interface-only package"


end LeanVHDL.ResolvedCore.Units
