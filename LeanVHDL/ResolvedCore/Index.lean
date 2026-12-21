/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Units
import LeanVHDL.ResolvedCore.Generics
import LeanVHDL.Standard.Declarations
import LeanVHDL.Standard.VHDL2008.STD.Standard
import LeanVHDL.Standard.VHDL2008.STD.TextIO
import LeanVHDL.Standard.VHDL2008.IEEE.StdLogic1164
import LeanVHDL.Standard.VHDL2008.IEEE.NumericStd
import LeanVHDL.ResolvedCore.SourceView

/-!
# Indexing VHDL libraries

The indexer collects design units and their nested declarations across logical libraries. It
records where names become visible, links secondary units to their primaries and follows
package and context dependencies.

`indexFiles` supplies the embedded STANDARD and remaining built-in interfaces.
`indexStandardFiles` indexes the quoted standard library itself. Both retain declaration
syntax and pending work for later stages.
-/

namespace LeanVHDL.ResolvedCore
open VHDLFrontEnd

/-- Resolve an IEEE service by its library, designator and complete source tree. -/
private def Units.Index.ieeePackage? (index : Units.Index) (name : String)
    (tree : CST.Tree) : Option DeclId := do
  let ieee ← index.libraries.find? (·.name.key == "ieee")
  let [pkg] ← (index.names.selectMember ieee.declaration (.identifier (.basic name))).toOption | none
  let decl ← index.names.declarations[pkg.index]?
  let source ← index.sources[decl.origin.source]?
  guard (source.library.toLower == "ieee" && source.tree == tree)
  return pkg

/-- Only the embedded logic declaration owns the reserved logic type IDs. -/
def Units.Index.logicPackage? (index : Units.Index) : Option DeclId :=
  index.ieeePackage? "std_logic_1164" Standard.IEEE.stdLogic1164

/-- Only the embedded numeric declaration owns the two numeric vector IDs. -/
def Units.Index.numericPackage? (index : Units.Index) : Option DeclId :=
  index.ieeePackage? "numeric_std" Standard.IEEE.numericStd

/-- Recognize a specialized body only when it completes the quoted declaration. -/
private def Units.Index.ieeeBody (index : Units.Index) (source : Nat)
    (primary packageId : Option DeclId) (tree : CST.Tree) : Bool :=
  primary.isSome && primary == packageId &&
    index.sources[source]?.any (fun file => file.library.toLower == "ieee" && file.tree == tree)

/-- The original logic body supplies the truth tables and clock predicates. -/
def Units.Index.isLogicBody (index : Units.Index) (source : Nat) (primary : Option DeclId) : Bool :=
  index.ieeeBody source primary index.logicPackage? Standard.IEEE.stdLogic1164Body

/-- The original numeric body supplies the profiles for vector arithmetic. -/
def Units.Index.isNumericBody (index : Units.Index) (source : Nat) (primary : Option DeclId) : Bool :=
  index.ieeeBody source primary index.numericPackage? Standard.IEEE.numericStdBody

/-- Resolve the STD library and its unique STANDARD package by declaration identity.
Both the indexer and semantic bootstrap use these IDs to distinguish STANDARD from
an identically named package in a different logical library. -/
def Units.Index.standardDeclarations (index : Units.Index) : Result (DeclId × DeclId) := do
  let some std := index.libraries.find? (·.name.key == "std")
    | errorAt {} .invalidCore "missing STD library"
  let [standard] ← index.names.selectMember std.declaration (.identifier (.basic "standard"))
    | errorAt {} .invalidCore "expected a single STD.STANDARD declaration"
  let decl ← index.names.getDeclaration standard
  unless decl.kind == .package_ do
    errorAt decl.origin .invalidCore "STD.STANDARD must be a package"
  return (std.declaration, standard)

namespace UnitIndex
open Names

private structure Header where
  kind : Units.Kind
  library : DeclId
  declaration : DeclId
  primary : Option DeclId := none
  tree : CST.Tree
  context : CST.Tree
  origin : Origin
  deriving Inhabited

private structure State where
  index : Units.Index
  headers : Array Header := #[]
  /-- The catalog reader keeps unbound interfaces for bootstrap inspection. -/
  specialize : Bool := false
  /-- Reject expansion cycles even when every instance has a different identity. -/
  expanding : List DeclId := []
  /-- Pending entity instances carry the caller's point through unit indexing. -/
  entitySites : List (DeclId × Point × Nat × CST.Tree) := []
  /-- Local templates retain the lexical region of their declaration. -/
  localPackages : List (Header × ScopeId) := []
  /-- A generic subprogram body can complete an earlier specification. -/
  completions : List (DeclId × ScopeId × Nat × CST.Tree) := []
  secondaryScopes : List (DeclId × ScopeId) := []
  deriving Inhabited

private abbrev Build := StateT State (Except Diagnostics)

private def raise (origin : Origin) (code : ErrorCode) (message : String) : Build α :=
  liftM (errorAt origin code message)

private def names : Build Environment := return (← get).index.names
private def setNames (env : Environment) : Build Unit :=
  modify fun state => {state with index := {state.index with names := env}}

private def openRegion (kind : ScopeKind) (parent : ScopeId) : Build ScopeId := do
  let (id, env) ← (← names).openScope kind parent
  setNames env
  return id

private def declare (scope : ScopeId) (name : Designator) (kind : DeclKind)
    (origin : Origin) (tree : Option CST.Tree := none) (visibleAt : Option Names.Point := none) : Build DeclId := do
  let beforeDecl := visibleAt.getD ((← names).point scope)
  if kind == .type_ then
    if let some tree := tree then
      let env ← names
      let previous := (env.scopes[scope.index]!).declarations.find? fun id =>
        (env.declarations[id.index]?).any (fun d => d.name.key == name.key && d.kind == .type_)
      if let some id := previous then
        let incomplete := (← get).index.declarations.toList.filter (·.declaration == id)
        if incomplete.length == 1 && !View.hasToken "is" incomplete.head!.tree && View.hasToken "is" tree then
          modify fun state => {state with index := {state.index with declarations := state.index.declarations.push {declaration := id, tree, visibleAt := beforeDecl, completion := true}}}
          return id
  let signature := if kind.overloadable then Signature.pending else .ordinary
  let (id, env) ← (← names).declare scope name kind origin signature
  setNames env
  if let some tree := tree then
    modify fun state => {state with index := {state.index with
      declarations := state.index.declarations.push {declaration := id, tree, visibleAt := beforeDecl}}}
  return id

private def setMembers (id : DeclId) (scope : ScopeId) : Build Unit := do
  setNames (← (← names).setMemberScope id scope)

private def bindLibrary (scope : ScopeId) (name : Identifier) (library : DeclId) : Build Unit := do
  setNames (← (← names).bindDirect scope (.identifier name) library)

private def getLibrary (name : String) (origin : Origin) : Build Units.Library := do
  let some library := (← get).index.libraries.find? (fun lib => lib.name.key == name)
    | raise origin .unknownLibrary s!"unknown logical library '{name}'"
  return library

private def addLibrary (registry : ScopeId) (name : Identifier) : Build Units.Library := do
  if let some library := (← get).index.libraries.find? (fun lib => lib.name.key == name.key) then return library
  let id ← declare registry (.identifier name) .library {}
  -- The registry is not an ancestor of unit scopes: library clauses matter.
  let scope ← openRegion .library ⟨0⟩
  setMembers id scope
  let library : Units.Library := {name, declaration := id, scope}
  modify fun state => {state with index := {state.index with libraries := state.index.libraries.push library}}
  return library

private def declaredName (source : Nat) (tree : CST.Tree) : Result Designator := do
  let some token := (View.directTokens tree).find? fun token =>
    [.identifier, .extendedIdentifier, .string, .character].contains token.kind
    | errorAt (View.origin source tree) .unsupported "expected declaration designator"
  return Designator.ofToken token

private def selectedParts (source : Nat) (tree : CST.Tree) : Result (List Designator) := do
  if tree.tokens.any (fun token => !([.identifier, .extendedIdentifier, .string, .character].contains token.kind) && token.text != "." && token.canonical != "all") then
    errorAt (View.origin source tree) .unsupported "expected a simple or selected declaration name"
  return tree.tokens.filterMap fun token =>
    if token.text == "." then none else some (Designator.ofToken token)

private def unitKind (tree : CST.Tree) : Option Units.Kind :=
  match tree.kind? with
  | some .entityDecl => some .entity | some .architectureBody => some .architecture
  | some .packageDecl => some .package_ | some .packageBody => some .packageBody
  | some .packageInstantiation => some .packageInstance | some .contextDecl => some .context_
  | some .configurationDecl => some .configuration | _ => none

private def declKind : Units.Kind → DeclKind
  | .entity => .entity | .architecture => .architecture | .package_ | .packageInstance => .package_
  | .packageBody => .packageBody | .context_ => .context_ | .configuration => .configuration

private def scopeKind : Units.Kind → ScopeKind
  | .entity => .entity | .architecture => .architecture | .package_ | .packageInstance => .package_
  | .packageBody => .packageBody | .context_ => .context_ | .configuration => .configuration

private def headerName (header : Header) : Build Designator :=
  return (← (← names).getDeclaration header.declaration).name

private def addHeader (library : Units.Library) (context body : CST.Tree) (source : Nat) : Build Unit := do
  let origin := View.origin source body
  let some kind := unitKind body | raise origin .unsupported "unsupported library unit"
  let name ← declaredName source body
  if let .identifier name := name then View.checkEndName source name body
  let mut primary := none
  let mut scope := library.scope
  if kind.secondary then
    let primaryName ← if kind == .architecture then
      declaredName source (← View.required source .name body)
      else pure name
    let env ← names
    let candidates ← env.selectMember library.declaration primaryName
    let expected := if kind == .architecture then DeclKind.entity else .package_
    let candidates := candidates.filter fun id => (env.declarations[id.index]?).any (·.kind == expected)
    let [id] := candidates | raise origin .unresolvedName "secondary unit has no matching primary unit"
    primary := some id
    if let some (_, existing) := (← get).secondaryScopes.find? (fun (owner, _) => owner == id) then scope := existing
    else
      scope ← openRegion .secondaryUnits ⟨0⟩
      modify fun state => {state with secondaryScopes := state.secondaryScopes ++ [(id, scope)]}
  let declaration ← declare scope name (declKind kind) origin (some body)
  modify fun state => {state with headers := state.headers.push {
      kind, library := library.declaration, declaration, primary, tree := body, context, origin}}

private def addImplicitOperators (scope : ScopeId) (owner : DeclId) (tree : CST.Tree) : Build Unit := do
  if View.hasToken "file" tree then
    let origin := (← (← names).getDeclaration owner).origin
    let id ← declare scope (.identifier (.basic "endfile")) .function_ origin
    modify fun state => {state with index := {state.index with
      implicitOperators := state.index.implicitOperators.push {
        declaration := id, owner, operator := "endfile", arity := 1, layout := .endfile}}}
  -- The IEEE aliases TO_BSTRING and TO_BINARY_STRING refer to the
  -- implicit TO_STRING declared alongside the two logic types.
  let index := (← get).index
  let ownerDecl ← index.names.getDeclaration owner
  let numericArray := ["id:unresolved_signed", "id:unresolved_unsigned"].contains ownerDecl.name.key &&
    index.numericPackage?.any (fun id => index.names.declarations[id.index]?.any (·.memberScope == some scope))
  let logic := ["id:std_ulogic", "id:std_ulogic_vector"].contains ownerDecl.name.key &&
    index.logicPackage?.any (fun id => index.names.declarations[id.index]?.any (·.memberScope == some scope))
  if logic || numericArray then
    let id ← declare scope (.identifier (.basic "to_string")) .function_ ownerDecl.origin
    modify fun state => {state with index := {state.index with
      implicitOperators := state.index.implicitOperators.push {
        declaration := id, owner, operator := "to_string", arity := 1, layout := .toString}}}
  let comparison := ["=", "/=", "<", "<=", ">", ">="]
  let equalOnly := ["=", "/="]
  let numeric := (View.child? .rangeType tree).isSome
  let array := (View.child? .arrayType tree).isSome
  let enumeration := (View.child? .enumerationType tree).isSome
  let scalar := enumeration || numeric
  let comparable := scalar || array || (View.child? .recordType tree).isSome || (View.child? .accessType tree).isSome
  let mut specs : List (String × Nat × Units.ImplicitLayout) := []
  -- NUMERIC_STD explicitly replaces all six array comparisons.
  if comparable && !numericArray then
    specs := (if scalar || array then comparison else equalOnly).map (fun op => (op, 2, .comparison))
  -- Only STANDARD.BIT and STANDARD.BOOLEAN have predefined scalar logic.
  -- A local enumeration with either spelling keeps the usual comparisons.
  let mut scalarLogic := false
  if enumeration then
    let env ← names
    let decl ← env.getDeclaration owner
    if ["id:bit", "id:boolean"].contains decl.name.key then
      let (_, standard) ← (← get).index.standardDeclarations
      scalarLogic := (← env.getDeclaration standard).memberScope == some scope
      if scalarLogic && decl.name.key == "id:bit" then
        specs := specs ++ [("??", 1, .condition)]
  if numeric then
    specs := specs ++ ["+", "-", "*", "/", "mod", "rem"].map (fun op => (op, 2, .same)) ++
      ["+", "-", "abs"].map (fun op => (op, 1, .same)) ++ [("**", 2, .exponent)]
    for layout in [.integerLeft, .integerRight, .realLeft, .realRight] do
      specs := specs ++ [("*", 2, layout)]
    specs := specs ++ [("/", 2, .integerRight), ("/", 2, .realRight), ("/", 2, .ratio)]
  if array then
    specs := specs ++ [("&", 2, .same), ("&", 2, .elementLeft), ("&", 2, .elementRight),
      ("&", 2, .elementPair)]
  if array || scalarLogic then
    specs := specs ++ ["and", "or", "nand", "nor", "xor", "xnor"].map
      (fun op => (op, 2, .same)) ++ [("not", 1, .same)]
  for (operator, arity, layout) in specs do
    let id ← declare scope (.operatorSymbol operator) .function_ (← (← names).getDeclaration owner).origin
    modify fun state => {state with index := {state.index with implicitOperators := state.index.implicitOperators.push {declaration := id, owner, operator, arity, layout}}}

mutual

/-- Index one unit after its primary and implicit package dependencies. The stack
tracks units still being visited, independently of the order of the input files. -/
private partial def indexUnit (declaration : DeclId) (stack : List DeclId) :
    Build Units.IndexedUnit := do
  if let some unit := (← get).index.units.find? (·.declaration == declaration) then return unit
  let some header := (← get).headers.find? (·.declaration == declaration)
    | raise {} .invalidCore "missing unit header"
  if stack.contains declaration then
    raise header.origin .cyclicDependency s!"cyclic unit/context dependency at '{(← headerName header).spelling}'"
  let stack := declaration :: stack
  let mut parent : ScopeId := ⟨0⟩
  let mut dependencies := []
  if let some primary := header.primary then
    let unit ← indexUnit primary stack
    parent := unit.scope
    dependencies := [primary]
  let contextScope ← openRegion .context_ parent
  let (std, standard) ← (← get).index.standardDeclarations
  bindLibrary contextScope (.basic "std") std
  bindLibrary contextScope (.basic "work") header.library
  -- STANDARD defines the implicit environment. Its own context cannot import it.
  if declaration != standard then
    if !(← get).index.externalPackages.contains standard then
      discard (indexUnit standard stack)
      dependencies := dependencies ++ [standard]
    let env ← names
    let some standardScope := (← env.getDeclaration standard).memberScope
      | raise header.origin .invalidCore "missing STANDARD interface"
    setNames (← env.use contextScope (.all standardScope))
  dependencies := dependencies ++ (← contextItems contextScope header.library header.origin.source header.context stack)
  let instantiate := header.kind == .packageInstance && (← get).specialize
  let mut contextScope := contextScope
  let mut scope := contextScope
  if !instantiate then
    scope ← openRegion (scopeKind header.kind) contextScope
    setMembers declaration scope
  let index := (← get).index
  let template := (← get).headers.find? (·.declaration == header.primary.getD declaration)
  if let some (_, caller, source, site) := (← get).entitySites.find? (·.1 == declaration) then
    dependencies := dependencies ++ (← bindGenerics scope header.origin.source header.tree
      caller source site stack true)
    dependencies := dependencies ++ (← indexRegion scope header.library header.origin.source
      (Generics.contents header.tree) stack)
  else if (← get).specialize && ((header.kind == .entity && Generics.requiresBinding header.tree) ||
      header.primary.any index.templates.contains) then
    -- The unbound declaration is a lookup target only. Its ports and statements
    -- are checked in the private units created for each direct instantiation.
    modify fun state => {state with index := {state.index with
      templates := declaration :: state.index.templates
      regions := state.index.regions.push {scope, tree := .node .designUnit []}}}
  else if instantiate then
    let point := (← names).point contextScope
    dependencies := dependencies ++ (← linkPackage point header.origin.source declaration header.tree stack)
    let (members, imports) ← instantiatePackage declaration point header.origin.source header.tree stack
    scope := members
    contextScope := ((← names).scopes[scope.index]!).parent.getD contextScope
    dependencies := dependencies ++ imports
  else if (← get).specialize && template.any (fun h => h.kind == .package_ &&
      (View.child? .genericClause h.tree).isSome) then
    -- Follow template dependencies even if no instance ever uses this package.
    for clause in View.children .genericClause header.tree do
      for formal in clause.find .interfacePackage do
        let label ← View.required header.origin.source .name formal
        let ([target], _) ← resolveParts ((← names).point scope)
          (← selectedParts header.origin.source label) stack header.origin
          | raise header.origin .ambiguous "ambiguous package formal"
        dependencies := dependencies ++ (← unitDependency target stack)
    modify fun state => {state with index := {state.index with
      regions := state.index.regions.push {scope, tree := header.tree}}}
  else if header.kind == .packageBody && (index.isLogicBody header.origin.source header.primary ||
      index.isNumericBody header.origin.source header.primary) then
    modify fun state => {state with index := {state.index with
      regions := state.index.regions.push {scope, tree := header.tree}}}
  else if header.kind == .packageInstance || header.kind == .context_ then
    let imports ← if header.kind == .packageInstance then
        linkPackage ((← names).point contextScope) header.origin.source declaration header.tree stack
      else contextItems scope header.library header.origin.source header.tree stack
    dependencies := dependencies ++ imports
    modify fun state => {state with index := {state.index with
      regions := state.index.regions.push {scope, tree := header.tree}}}
  else
    dependencies := dependencies ++ (← indexRegion scope header.library header.origin.source header.tree stack)
  if declaration == standard then
    setNames (← Standard.installEdges (← names) scope)
  let unit : Units.IndexedUnit := {
    kind := header.kind, library := header.library, declaration, primary := header.primary,
    scope, contextScope, dependencies := dependencies.eraseDups, tree := header.tree,
    context := header.context, origin := header.origin}
  modify fun state => {state with index := {state.index with units := state.index.units.push unit}}
  return unit

/-- Source units must precede their consumers. Built-in packages are already
available, and a local declaration introduces no separate unit dependency. -/
private partial def unitDependency (id : DeclId) (stack : List DeclId) : Build (List DeclId) := do
  if (← get).headers.any (·.declaration == id) then
    discard (indexUnit id stack)
    return [id]
  if (← get).index.externalPackages.contains id then return [id]
  return []

/-- Follow the packages in a selected name, indexing a source package before
looking up its members. Retain the package owner for single-member imports. -/
private partial def resolveParts (point : Point) (parts : List Designator) (stack : List DeclId)
    (origin : Origin) : Build (List DeclId × List DeclId) := do
  let mut dependencies := []
  let first :: rest := parts | raise origin .unresolvedName "empty selected name"
  let env ← names
  let mut candidates ← env.lookup point first
  for part in rest do
    let [id] := candidates | raise origin .unresolvedName "selected-name prefix is not unique"
    let prefixDecl ← (← names).getDeclaration id
    if prefixDecl.kind != .library && prefixDecl.kind != .package_ then
      raise prefixDecl.origin .invalidBinding "use/context selected-name prefixes must denote libraries or packages"
    dependencies := dependencies ++ (← unitDependency id stack)
    candidates ← (← names).selectMember id part
  if candidates.isEmpty then raise origin .unresolvedName "selected declaration does not exist"
  return (candidates, dependencies)

/-- Link a package instance or formal to a generic package declaration. Selected
library units in the map are dependencies even when the map cannot yet be typed. -/
private partial def linkPackage (point : Point) (source : Nat) (id : DeclId)
    (tree : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  let origin := View.origin source tree
  let owner :: _ := stack | raise origin .invalidCore "package reference outside a unit"
  let name ← View.required source .name tree
  let ([template], _) ← resolveParts point (← selectedParts source name) stack (View.origin source name)
    | raise origin .ambiguous "generic package name is not unique"
  let state ← get
  let some header := (state.headers.find? (·.declaration == template)).orElse fun _ =>
      (state.localPackages.find? (·.1.declaration == template)).map Prod.fst
    | raise origin .invalidBinding "expected a generic package declaration"
  unless header.kind == .package_ && (View.child? .genericClause header.tree).isSome do
    raise origin .invalidBinding "expected a generic package declaration"
  let mut dependencies ← unitDependency template stack
  if let some map := View.child? .genericMap tree then
    for actual in map.find .name do
      let first :: dot :: second :: _ := actual.tokens | continue
      if dot.text != "." then continue
      let env ← names
      let [lib] ← env.lookup point (Designator.ofToken first) | continue
      if (← env.getDeclaration lib).kind != .library then continue
      let [unit] ← env.selectMember lib (Designator.ofToken second)
        | raise (View.origin source actual) .unresolvedName "unknown library unit in generic map"
      dependencies := dependencies ++ (← unitDependency unit stack)
  modify fun state => {state with index := {state.index with
    packageLinks := state.index.packageLinks.push
      {owner, declaration := id, template, specialized := state.specialize}}}
  return dependencies

/-- Bind each formal in a fresh scope. Resolve explicit names at the caller and
defaults before the formal's own declaration. Boxed subprograms use the caller. -/
private partial def bindGenerics (scope : ScopeId) (source : Nat) (template : CST.Tree)
    (caller : Point) (actualSource : Nat) (instanceTree : CST.Tree) (stack : List DeclId)
    (entity : Bool := false) :
    Build (List DeclId) := do
  let clause ← View.required source .genericClause template
  let mut dependencies := []
  for formal in ← Generics.associate actualSource clause instanceTree do
    let before := (← names).point scope
    let name := Designator.ofToken formal.token
    let tree := formal.tree
    let origin := View.origin source tree
    let kind := match tree.kind? with
      | some .interfaceType => DeclKind.subtype_
      | some .interfaceSubprogram => .overloadAlias
      | some .interfacePackage => .package_
      | _ => .constant
    if entity && kind == .constant then
      discard (declare scope name .generic_ origin (some tree))
      continue
    let id ← declare scope name kind origin (some tree)
    let (point, actual) ← if let some actual := formal.actual then pure (caller, actual)
      else if kind == .overloadAlias && View.hasToken "<>" tree then
        pure (caller, CST.Tree.node .name [.token formal.token])
      else if kind == .overloadAlias && View.hasToken "is" tree then
        pure (before, (View.children .name tree).getLast!)
      else if let some value := View.child? .expression tree then pure (before, value)
      else raise (View.origin actualSource instanceTree) .typeMismatch s!"missing actual for generic '{name.spelling}'"
    if kind == .package_ then
      dependencies := dependencies ++ (← linkPackage before source id tree stack)
      let ([target], _) ← resolveParts point (← selectedParts actualSource actual) stack origin
        | raise origin .ambiguous "package actual is not unique"
      dependencies := dependencies ++ (← unitDependency target stack)
      let links := (← get).index.packageLinks
      let some expected := links.find? (·.declaration == id)
        | raise origin .invalidCore "missing package formal"
      unless links.any (fun link => link.declaration == target && link.template == expected.template) do
        raise origin .typeMismatch "package actual is not an instance of the required template"
      let some members := (← (← names).getDeclaration target).memberScope
        | raise origin .invalidBinding "package actual has no members"
      let mapping ← View.required source .genericMap tree
      if !View.hasToken "<>" mapping then
        -- A constrained interface package describes a second generic map.
        -- Bind it separately, then compare typed actuals after overload resolution.
        let state ← get
        let some description := state.index.declarations.find? (·.declaration == expected.template)
          | raise origin .invalidCore "missing package formal template"
        let file := (← (← names).getDeclaration expected.template).origin.source
        let parent := (state.index.units.find? (·.declaration == expected.template)).map
          (·.contextScope) |>.getD description.visibleAt.scope
        let probe ← openRegion .package_ parent
        let request := if View.hasToken "default" mapping then
            CST.Tree.node .packageInstantiation [] else tree
        if state.expanding.contains expected.template then
          raise origin .cyclicDependency "recursive interface package constraint"
        modify fun s => {s with expanding := expected.template :: state.expanding}
        dependencies := dependencies ++ (← bindGenerics probe file description.tree before source request stack)
        let env ← names
        let required := env.scopes[probe.index]!.declarations
        let supplied := env.scopes[members.index]!.declarations.take required.length
        if supplied.length != required.length then raise origin .invalidCore "incomplete package map"
        modify fun s => {s with expanding := state.expanding, index := {s.index with
          genericChecks := s.index.genericChecks ++ (required.zip supplied).toArray}}
      setMembers id members
    modify fun state => {state with index := {state.index with
      actuals := state.index.actuals.push {declaration := id, point, tree := actual}}}
  return dependencies

/-- Reindex the declaration and its body together. The public scope inherits
the template's context and the body sees private declarations only locally. -/
private partial def instantiatePackage (id : DeclId) (caller : Point) (source : Nat)
    (tree : CST.Tree) (stack : List DeclId) : Build (ScopeId × List DeclId) := do
  let state ← get
  let some link := state.index.packageLinks.find? (·.declaration == id)
    | raise {} .invalidCore "missing package template"
  let (template, parent) ← if let some pair := state.localPackages.find?
      (·.1.declaration == link.template) then pure pair
    else do
      let unit ← indexUnit link.template stack
      let some header := state.headers.find? (·.declaration == link.template)
        | raise unit.origin .invalidCore "missing package header"
      pure (header, unit.contextScope)
  if state.expanding.contains link.template then
    raise template.origin .cyclicDependency "recursive package instantiation"
  modify fun s => {s with expanding := link.template :: state.expanding}
  let scope ← openRegion .package_ parent
  setMembers id scope
  let mut deps ← bindGenerics scope template.origin.source template.tree caller source tree stack
  deps := deps ++ (← indexRegion scope template.library template.origin.source
    (Generics.contents template.tree) stack)
  let body := (state.headers.find? (·.primary == some link.template)).orElse fun _ =>
    (state.localPackages.find? (·.1.primary == some link.template)).map Prod.fst
  if let some body := body then
    let context ← openRegion .context_ scope
    deps := deps ++ (← contextItems context template.library body.origin.source body.context stack)
    let privateScope ← openRegion .packageBody context
    deps := deps ++ (← indexRegion privateScope template.library body.origin.source body.tree stack)
  modify fun s => {s with expanding := state.expanding}
  return (scope, deps)

/-- Index formal packages in declaration order. Each has a separate member scope
whose contents depend on specialization. Grouped objects share one visibility point. -/
private partial def addInterface (scope : ScopeId) (source : Nat) (tree : CST.Tree)
    (kind : DeclKind) (stack : List DeclId) : Build (List DeclId) := do
  let mut dependencies := []
  for parameterList in View.children .parameterList tree do
    for item in View.children .interfaceDecl parameterList do
      if (View.child? .interfaceType item).isSome || (View.child? .interfaceSubprogram item).isSome then
        raise (View.origin source item) .unsupported "nonobject generic requires a specialized interface"
      if let some formal := View.child? .interfacePackage item then
        let point := (← names).point scope
        let id ← declare scope (← declaredName source formal) .package_
          (View.origin source formal) (some formal)
        dependencies := dependencies ++ (← linkPackage point source id formal stack)
        setMembers id (← openRegion .package_ scope)
        continue
      let identifiers ← View.required source .identifierList item
      let beforeDecl := (← names).point scope
      for token in identifiers.tokens do
        if token.kind == .identifier || token.kind == .extendedIdentifier then
          let _ ← declare scope (Designator.ofToken token) kind (View.origin source item) (some item) (some beforeDecl)
          pure ()
  return dependencies

private partial def contextItems (scope : ScopeId) (library : DeclId) (source : Nat)
    (tree : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  let mut dependencies := []
  for clause in View.nodes tree do
    if clause.kind? == some .libraryClause then
      for name in View.children .name clause do
        let parts ← selectedParts source name
        let [.identifier identifier] := parts | raise (View.origin source name) .unknownLibrary "expected a logical library identifier"
        let target ← if identifier.key == "work" then pure library else pure (← getLibrary identifier.key (View.origin source name)).declaration
        bindLibrary scope identifier target
    else if clause.kind? == some .useClause then
      for name in View.children .name clause do
        let parts ← selectedParts source name
        let isAll := name.tokens.getLast?.any (·.canonical == "all")
        let (targets, owners) ← resolveParts ((← names).point scope)
          (if isAll then parts.dropLast else parts) stack (View.origin source name)
        dependencies := dependencies ++ owners
        for id in targets do
          dependencies := dependencies ++ (← unitDependency id stack)
        if isAll then
          let [id] := targets | raise (View.origin source name) .ambiguous "use .all prefix is not unique"
          let declaration ← (← names).getDeclaration id
          if declaration.kind != .package_ then raise (View.origin source name) .unknownPackage "use .all requires a package"
          let some members := declaration.memberScope | raise (View.origin source name) .unknownPackage "package has no member scope"
          setNames (← (← names).use scope (.all members) (View.origin source name))
        else
          for target in targets do
            setNames (← (← names).use scope (.declaration target) (View.origin source name))
    else if clause.kind? == some .contextReference then
      for name in View.children .name clause do
        let ([id], _) ← resolveParts ((← names).point scope)
          (← selectedParts source name) stack (View.origin source name)
          | raise (View.origin source name) .ambiguous "context reference is not unique"
        let declaration ← (← names).getDeclaration id
        if declaration.kind != .context_ then raise (View.origin source name) .invalidBinding "expected a context declaration"
        let unit ← indexUnit id stack
        let imported := (← names).scopes[unit.scope.index]!
        for binding in imported.directBindings do
          setNames (← (← names).bindDirect scope binding.name binding.target)
        for clause in imported.uses do
          setNames (← (← names).use scope clause.target (View.origin source name))
        dependencies := dependencies ++ [id]
    else if tree.kind? != some .contextDecl then
      raise (View.origin source clause) .unsupported "unsupported context item"
  return dependencies.eraseDups

private partial def indexRegion (scope : ScopeId) (library : DeclId) (source : Nat)
    (tree : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  let mut dependencies := []
  let mut statementsAt := none
  if tree.kind? == some .blockStmt && (View.child? .expression tree).isSome then
    let _ ← declare scope (.identifier (.basic "guard")) .signal (View.origin source tree) (some tree)
    pure ()
  for child in View.nodes tree do
    match child.kind? with
    | some .name | some .sensitivityList | some .expression | some .range | some .subtypeIndication
    | some .genericMap | some .portMap | some .choice | some .blockConfiguration => pure ()
    | some .genericClause =>
      dependencies := dependencies ++ (← addInterface scope source child .generic_ stack)
    | some .portClause =>
      dependencies := dependencies ++ (← addInterface scope source child .port stack)
    | some .elsifBranch | some .elseBranch | some .caseAlternative =>
      -- Generate alternatives have independent declarative regions.
      let parent := ((← names).scopes[scope.index]!).parent.getD scope
      let alternative ← openRegion .generate parent
      dependencies := dependencies ++ (← indexRegion alternative library source child stack)
    | some .parameterList =>
      dependencies := dependencies ++ (← addInterface scope source (.node .genericClause [child]) .parameter stack)
    | some .useClause =>
      dependencies := dependencies ++ (← contextItems scope library source (.node .contextClause [child]) stack)
    | some .concurrentStatements | some .sequentialStatements =>
      statementsAt := some ((← names).point scope)
      dependencies := dependencies ++ (← indexStatements scope library source child stack)
    | _ => dependencies := dependencies ++ (← indexDeclaration scope library source child stack)
  modify fun state => {state with index := {state.index with regions := state.index.regions.push {scope, tree, statementsAt}}}
  return dependencies

private partial def indexDeclaration (scope : ScopeId) (library : DeclId) (source : Nat)
    (tree : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  let origin := View.origin source tree
  if tree.kind? == some .configurationSpec then
    modify fun state => {state with index := {state.index with configurationSites := state.index.configurationSites.push {scope,tree,visibleAt := (state.index.names.point scope),source}}}
    return []
  if tree.kind? == some .packageInstantiation && (← get).specialize then
    let point := (← names).point scope
    let id ← declare scope (← declaredName source tree) .package_ origin (some tree)
    let deps ← linkPackage point source id tree stack
    let (_, imports) ← instantiatePackage id point source tree stack
    return deps ++ imports
  if tree.kind? == some .packageDecl then
    let id ← declare scope (← declaredName source tree) .package_ origin (some tree)
    if (View.child? .genericClause tree).isSome then
      let header : Header := {
        kind := .package_, declaration := id, library, tree, origin, context := .node .contextClause []}
      modify fun s => {s with localPackages := (header, scope) :: s.localPackages}
      return []
    let members ← openRegion .package_ scope
    setMembers id members
    return ← indexRegion members library source tree stack
  if tree.kind? == some .packageBody then
    let [id] ← (← names).lookup ((← names).point scope) (← declaredName source tree)
      | raise origin .unresolvedName "missing nested package declaration"
    let pkg ← (← names).getDeclaration id
    unless pkg.kind == .package_ && pkg.scope == scope do
      raise origin .invalidBinding "expected a local package declaration"
    if (← get).localPackages.any (·.1.declaration == id) then
      if (← get).localPackages.any (·.1.primary == some id) then
        raise origin .duplicate "duplicate nested generic package body"
      let header : Header := {
        kind := .packageBody, declaration := id, primary := some id, library, tree, origin,
        context := .node .contextClause []}
      modify fun s => {s with localPackages := s.localPackages ++ [(header, scope)]}
      return []
    let some parent := pkg.memberScope | raise origin .invalidBinding "missing package scope"
    return ← indexRegion (← openRegion .packageBody parent) library source tree stack
  if [some .subprogramDecl, some .subprogramBody].contains tree.kind? then
    if (View.child? .genericClause tree).isSome then
      let name ← declaredName source tree
      let env ← names
      if tree.kind? == some .subprogramBody then
        if let [id] ← env.lookup (env.point scope) name then
          let previous ← env.getDeclaration id
          if previous.kind == .subprogramTemplate &&
              (previous.scope == scope || env.scopes[scope.index]!.kind == .packageBody) then
            let state ← get
            let some spec := state.index.declarations.find? (·.declaration == id)
              | raise origin .invalidCore "missing generic subprogram specification"
            if state.completions.any (·.1 == id) || spec.tree.kind? == some .subprogramBody then
              raise origin .duplicate "duplicate generic subprogram body"
            let header := spec.tree.tokens.dropLast.map (·.canonical)
            if (tree.tokens.take header.length).map (·.canonical) != header then
              raise origin .invalidBinding "generic subprogram body does not conform"
            modify fun s => {s with completions := (id, scope, source, tree) :: s.completions}
            return []
      discard (declare scope name .subprogramTemplate origin (some tree))
      return []
    if View.hasToken "new" tree then
      let caller := (← names).point scope
      let label ← View.required source .name tree
      if (View.child? .signature tree).isSome then
        raise origin .unsupported "explicit generic subprogram instantiation signature"
      let ([target], deps) ← resolveParts caller (← selectedParts source label) stack origin
        | raise origin .ambiguous "generic subprogram name is not unique"
      let d ← (← names).getDeclaration target
      let state ← get
      let some template := state.index.declarations.find? (·.declaration == target)
        | raise origin .invalidBinding "missing generic subprogram"
      let (_, parent, file, definition) := (state.completions.find? (·.1 == target)).getD
        (target, d.scope, d.origin.source, template.tree)
      unless d.kind == .subprogramTemplate && definition.kind? == some .subprogramBody &&
          View.hasToken "function" tree == View.hasToken "function" definition do
        raise origin .invalidBinding "expected a matching generic subprogram body"
      if state.expanding.contains target then
        raise origin .cyclicDependency "recursive subprogram instantiation"
      modify fun s => {s with expanding := target :: state.expanding}
      let kind := if View.hasToken "function" tree then DeclKind.function_ else .procedure
      let body := Generics.contents definition
      let id ← declare scope (← declaredName source tree) kind (View.origin file body) (some body)
      let members ← openRegion .subprogram parent
      setMembers id members
      let bindings ← bindGenerics members file definition caller source tree stack
      let imports ← indexRegion members library file body stack
      modify fun s => {s with expanding := state.expanding}
      return deps ++ bindings ++ imports
  let kind ← match tree.kind? with
    | some .signalDecl => pure DeclKind.signal
    | some .constantDecl => pure .constant
    | some .variableDecl => pure (if View.hasToken "shared" tree then .sharedVariable else .variable)
    | some .fileDecl => pure .file
    | some .typeDecl => pure .type_
    | some .subtypeDecl => pure .subtype_
    | some .aliasDecl =>
      pure (if (View.child? .signature tree).isSome then .overloadAlias else .alias_)
    | some .attributeDecl =>
      -- Attribute specifications reference an existing name; they do not declare it.
      if View.hasToken "of" tree then
        modify fun state => {state with index := {state.index with
          attributeSites := state.index.attributeSites.push {tree, source, visibleAt := state.index.names.point scope}}}
        return []
      pure .attribute_
    | some .componentDecl => pure .component
    | some .subprogramDecl | some .subprogramBody =>
      pure (if View.hasToken "function" tree then .function_ else .procedure)
    | some .packageDecl | some .packageBody | some .packageInstantiation =>
      raise origin .unsupported "unbound catalog package declaration"
    | _ => raise origin .unsupported s!"cannot index declaration {repr tree.kind?}"
  let beforeDecl := (← names).point scope
  let declared ← if let some identifiers := View.child? .identifierList tree then
    (identifiers.tokens.filter (fun token => token.kind == .identifier || token.kind == .extendedIdentifier)).mapM fun token => declare scope (Designator.ofToken token) kind origin (some tree) (some beforeDecl)
  else do
    let id ← declare scope (← declaredName source tree) kind origin (some tree) (some beforeDecl)
    pure [id]
  let mut dependencies := []
  if kind == .component || kind == .function_ || kind == .procedure then
    let childScope ← openRegion (if kind == .component then .component else .subprogram) scope
    for id in declared do setMembers id childScope
    dependencies := dependencies ++ (← indexRegion childScope library source tree stack)
  if kind == .type_ then
    for owner in declared do addImplicitOperators scope owner tree
    if let some enumeration := View.child? .enumerationType tree then
      for token in View.directTokens enumeration do
        if token.kind == .identifier || token.kind == .extendedIdentifier || token.kind == .character then
          let _ ← declare scope (Designator.ofToken token) .enumerationLiteral (View.origin source (.token token)) (some tree)
          pure ()
    if let some record := View.child? .recordType tree then
      let fields ← openRegion .record_ scope
      for id in declared do setMembers id fields
      for names in View.children .identifierList record do
        for token in names.tokens.filter (fun token => token.kind == .identifier || token.kind == .extendedIdentifier) do
          let _ ← declare fields (Designator.ofToken token) .field (View.origin source names) (some record)
          pure ()
    for physical in tree.find .physicalType do
      -- Unit names occur immediately in this node; expressions contain referenced units.
      for token in (View.directTokens physical).takeWhile (·.canonical != "end") do
        if token.kind == .identifier || token.kind == .extendedIdentifier then
          let _ ← declare scope (Designator.ofToken token) .physicalUnit (View.origin source (.token token)) (some physical)
          pure ()
  return dependencies

/-- Give a direct entity instance its own typed interface and architectures.
Private headers keep the original spelling for diagnostics without introducing
a second publicly visible homograph in the logical library. -/
private partial def specializeEntity (scope : ScopeId) (source : Nat) (tree : CST.Tree)
    (stack : List DeclId) : Build Unit := do
  let state ← get
  let caller := state.index.names.point scope
  let name ← View.required source .name tree
  let parts := (name.tokens.takeWhile (·.text != "(")).filterMap fun token =>
    if token.text == "." then none else some (Designator.ofToken token)
  let .ok [id] := state.index.names.resolveSelected caller parts | return
  let some header := state.headers.find? (·.declaration == id) | return
  unless header.kind == .entity && Generics.requiresBinding header.tree do return
  if state.expanding.contains id then
    raise (View.origin source tree) .cyclicDependency "recursive generic entity instantiation"
  let registry ← openRegion .secondaryUnits ⟨0⟩
  let entity ← declare registry (← headerName header) .entity header.origin (some header.tree)
  let objectMap ← Generics.objectMap source header.tree tree
  modify fun s => {s with
    headers := s.headers.push {header with declaration := entity}
    expanding := id :: s.expanding
    entitySites := (entity, caller, source, tree) :: s.entitySites
    index := {s.index with entityBindings := s.index.entityBindings.push {scope, tree, entity, objectMap}}}
  discard (indexUnit entity stack)
  let secondary ← openRegion .secondaryUnits ⟨0⟩
  for arch in state.headers do
    if arch.primary != some id then continue
    let decl ← declare secondary (← headerName arch) .architecture arch.origin (some arch.tree)
    modify fun s => {s with headers := s.headers.push {arch with declaration := decl, primary := some entity}}
    discard (indexUnit decl stack)
  modify fun s => {s with expanding := state.expanding, entitySites := state.entitySites}

/-- Index the declarations introduced by labelled and nested statements. -/
private partial def indexStatements (scope : ScopeId) (library : DeclId) (source : Nat)
    (tree : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  let mut dependencies := []
  for statement in View.nodes tree do
    let (label, body) ← if statement.kind? == some .labelledStmt then do
      let [body] := View.nodes statement | raise (View.origin source statement) .unsupported "invalid labelled statement"
      let name ← declaredName source statement
      let id ← declare scope name .label (View.origin source statement) (some statement)
      pure (some id, body)
    else pure (none, statement)
    if body.kind? == some .instantiation && View.hasToken "entity" body && (← get).specialize then
      specializeEntity scope source body stack
    let regionKind := match body.kind? with
      | some .processStmt => some ScopeKind.process_
      | some .blockStmt => some .block_
      | some .forGenerate | some .ifGenerate | some .caseGenerate => some .generate
      | some .loopStmt => some .loop_
      | _ => none
    if let some kind := regionKind then
      let childScope ← openRegion kind scope
      if let some label := label then setMembers label childScope
      if (body.kind? == some .forGenerate || body.kind? == some .loopStmt) && View.hasToken "for" body then
        let name ← declaredName source body
        let _ ← declare childScope name .loopParameter (View.origin source body) (some body)
        pure ()
      dependencies := dependencies ++ (← indexRegion childScope library source body stack)
    else
      -- Conditional/case alternatives contain statement lists, not declarations.
      for child in View.nodes body do
        if child.kind? == some .sequentialStatements || child.kind? == some .concurrentStatements then
          dependencies := dependencies ++ (← indexStatements scope library source child stack)
        else if [.elsifBranch, .elseBranch, .caseAlternative].any (fun kind => child.kind? == some kind) then
          dependencies := dependencies ++ (← indexStatements scope library source (.node .sequentialStatements [child]) stack)
  return dependencies

end

/-- Choose how to supply the initial library scopes before collecting headers. -/
private inductive Prelude where
  /-- Install the interfaces and resolved profiles used by the semantic analyzer. -/
  | builtin
  /-- Obtain all package declarations from the input design units. -/
  | quoted

/-- Collect the headers before following primary and implicit package dependencies. -/
private def build (files : List SourceFile) (prelude : Prelude) : Build Unit := do
  let registry ← openRegion .library ⟨0⟩
  let _ ← addLibrary registry (.basic "std")
  let _ ← addLibrary registry (.basic "ieee")
  match prelude with
  | .builtin =>
    modify fun state => {state with specialize := true}
    let index ← Standard.install (← get).index
    modify fun state => {state with index}
  | .quoted =>
    unless files.any (fun f => f.library.toLower == "std" && f.tree == Standard.STD.standard) do
      raise {} .unknownPackage "expected the quoted STD.STANDARD package in library STD"
  let _ ← addLibrary registry (.basic "work")
  for file in files do
    let name := if file.library.startsWith "\\" then Identifier.extended file.library else .basic file.library
    let _ ← addLibrary registry name
    pure ()
  -- Primary-unit headers are available before secondary units and import dependencies.
  for secondary in [false, true] do
    for (file, source) in files.zipIdx do
      if file.tree.kind? != some .designFile then raise (View.origin source file.tree) .unsupported "expected a complete design file"
      let key := if file.library.startsWith "\\" then file.library else file.library.toLower
      let library ← getLibrary key ⟨source, none⟩
      for unit in View.children .designUnit file.tree do
        let context ← View.required source .contextClause unit
        let [body] := (View.nodes unit).filter (fun child => child.kind? != some .contextClause)
          | raise (View.origin source unit) .unsupported "expected one library unit"
        let some kind := unitKind body | raise (View.origin source body) .unsupported "unsupported library unit"
        if kind.secondary == secondary then addHeader library context body source
  for header in (← get).headers do
    let _ ← indexUnit header.declaration []
    pure ()

/-- Use the same validation and source numbering for both environments. -/
private def run (files : List SourceFile) (prelude : Prelude) : Result Units.Index := do
  let initial : State := {index := {sources := files.toArray, names := {}}}
  let (_, state) ← (build files prelude).run initial
  state.index.validate
  return state.index

end UnitIndex

/-- Append the predefined package so source IDs in the user's list remain stable.
The indexer follows dependencies before analyzing each consumer. -/
def indexFiles (files : List SourceFile) : Result Units.Index := do
  let standard : SourceFile := ⟨"std/v08/standard.vhdl", Standard.STD.standard, "std"⟩
  let textIO : SourceFile := ⟨"std/v08/textio.vhdl", Standard.STD.textIO, "std"⟩
  let logic : SourceFile := ⟨"ieee2008/std_logic_1164.vhdl", Standard.IEEE.stdLogic1164, "ieee"⟩
  let body : SourceFile := ⟨"ieee2008/std_logic_1164-body.vhdl", Standard.IEEE.stdLogic1164Body, "ieee"⟩
  let numeric : SourceFile := ⟨"ieee2008/numeric_std.vhdl", Standard.IEEE.numericStd, "ieee"⟩
  let arithmetic : SourceFile := ⟨"ieee2008/numeric_std-body.vhdl", Standard.IEEE.numericStdBody, "ieee"⟩
  let mentions := fun name => files.any fun file => file.tree.tokens.any (·.canonical == name)
  -- The IEEE interface imports TEXTIO for its LINE parameters.
  let packages := if mentions "numeric_std" then [standard, textIO, logic, body, numeric, arithmetic]
    else if mentions "std_logic_1164" then [standard, textIO, logic, body]
    else if mentions "textio" then [standard, textIO] else [standard]
  UnitIndex.run (files ++ packages) .builtin

/-- Index the embedded standard library and its consumers without installing synthetic
packages. The input must include the quoted STANDARD tree in STD. Its file name and
position are immaterial. The resulting index records source declarations and pending
profiles and bodies. Use `Semantic.analyzeIndex` to check the declarations. -/
def indexStandardFiles (files : List SourceFile) : Result Units.Index :=
  UnitIndex.run files .quoted

end LeanVHDL.ResolvedCore
