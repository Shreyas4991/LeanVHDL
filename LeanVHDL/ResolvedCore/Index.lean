/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import Std.Data.HashSet
import LeanVHDL.ResolvedCore.Units
import LeanVHDL.ResolvedCore.Generics
import LeanVHDL.Standard.Declarations
import LeanVHDL.Standard.Sources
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

/-- Only the original NUMERIC_BIT declaration owns the two BIT-based vector IDs. -/
def Units.Index.numericBitPackage? (index : Units.Index) : Option DeclId :=
  index.ieeePackage? "numeric_bit" Standard.IEEE.numericBit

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

/-- Check the NUMERIC_BIT body and the identity of its primary unit. -/
def Units.Index.isNumericBitBody (index : Units.Index) (source : Nat) (primary : Option DeclId) : Bool :=
  index.ieeeBody source primary index.numericBitPackage? Standard.IEEE.numericBitBody

/-- Identify the original MATH_REAL interface even in a mixed library catalog. -/
def Units.Index.mathRealPackage? (index : Units.Index) : Option DeclId :=
  index.ieeePackage? "math_real" Standard.IEEE.mathReal

/-- Only the matching embedded body may supply native elementary functions. -/
def Units.Index.isMathRealBody (index : Units.Index) (source : Nat) (primary : Option DeclId) : Bool :=
  index.ieeeBody source primary index.mathRealPackage? Standard.IEEE.mathRealBody

/-- The generic fixed-point declaration is the root of every native instance. -/
def Units.Index.fixedTemplate? (index : Units.Index) : Option DeclId :=
  index.ieeePackage? "fixed_generic_pkg" Standard.IEEE.fixedGenericPkg

/-- Only the embedded completion of FIXED_GENERIC_PKG has a native implementation. -/
def Units.Index.isFixedBody (index : Units.Index) (source : Nat) (primary : Option DeclId) : Bool :=
  index.ieeeBody source primary index.fixedTemplate? Standard.IEEE.fixedGenericPkgBody

/-- The generic floating-point declaration is the root of every native instance. -/
def Units.Index.floatTemplate? (index : Units.Index) : Option DeclId :=
  index.ieeePackage? "float_generic_pkg" Standard.IEEE.floatGenericPkg

/-- Identify the embedded completion of FLOAT_GENERIC_PKG. -/
def Units.Index.isFloatBody (index : Units.Index) (source : Nat) (primary : Option DeclId) : Bool :=
  index.ieeeBody source primary index.floatTemplate? Standard.IEEE.floatGenericPkgBody

/-- These embedded generic bodies have native evaluators. Treat user
packages with the same spelling as ordinary VHDL. -/
def Units.Index.isArithmeticBody (index : Units.Index) (source : Nat) (primary : Option DeclId) : Bool :=
  index.isFixedBody source primary || index.isFloatBody source primary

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
  /-- A caller-supplied map for the selected top, consumed once. -/
  rootMap : Option Units.RootMap := none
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

/-- A design unit awaiting allocation of its declaration ID. Keeping its
original tree preserves diagnostic offsets after a later replacement. -/
private structure PendingUnit where
  /-- Logical library containing the unit. -/
  library : Units.Library
  /-- Category of the primary or secondary unit. -/
  kind : Units.Kind
  /-- Canonical designator used for replacement within this library. -/
  name : Designator
  /-- A secondary unit's primary name distinguishes like-named architectures. -/
  primary : Option Designator
  /-- File index in the original batch. -/
  source : Nat
  /-- Context attached to this version of the unit. -/
  context : CST.Tree
  /-- Library unit including its own declarations and statements. -/
  body : CST.Tree

/-- Identify a unit before resolving imports or primary references. -/
private def pendingUnit (library : Units.Library) (source : Nat) (unit : CST.Tree) : Build PendingUnit := do
  let context ← View.required source .contextClause unit
  let [body] := (View.nodes unit).filter (fun child => child.kind? != some .contextClause)
    | raise (View.origin source unit) .unsupported "expected one library unit"
  let origin := View.origin source body
  let some kind := unitKind body | raise origin .unsupported "unsupported library unit"
  let name ← declaredName source body
  if let .identifier id := name then View.checkEndName source id body
  let primary ← match kind with
    | .architecture => pure (some (← declaredName source (← View.required source .name body)))
    | .packageBody => pure (some name)
    | _ => pure none
  return {library, source, kind, name, primary, context, body}

/-- Keep the last analysis of a unit in input order. Rebuild all dependents
from their source against the chosen primaries, including secondary units.
Different primary categories remain subject to ordinary name conflicts. -/
private def activeUnits (files : List SourceFile) : Build (List PendingUnit) := do
  let mut seen : Std.HashSet (Nat × Units.Kind × String × Option String) := {}
  let mut units := []
  for (file, source) in files.zipIdx.reverse do
    if file.tree.kind? != some .designFile then
      raise (View.origin source file.tree) .unsupported "expected a complete design file"
    let key := if file.library.startsWith "\\" then file.library else CST.foldBasic file.library
    let library ← getLibrary key ⟨source, none⟩
    for tree in (View.children .designUnit file.tree).reverse do
      let current ← pendingUnit library source tree
      let id := (library.declaration.index, current.kind, current.name.key, current.primary.map Designator.key)
      if seen.contains id then continue
      seen := seen.insert id
      units := current :: units
  return units

/-- Allocate a fresh header only after selection of active source versions. -/
private def addHeader (unit : PendingUnit) : Build Unit := do
  let {library, source, kind, name, body, context, ..} := unit
  let origin := View.origin source body
  let mut primary := none
  let mut scope := library.scope
  if let some primaryName := unit.primary then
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

/-- Register both open profiles. The three-argument READ is enabled later
only for files of unconstrained arrays. -/
private def indexFileOperations (scope : ScopeId) (owner : DeclId) : Build Unit := do
  let origin := (← (← names).getDeclaration owner).origin
  for (operator, arity) in [("file_open", 3), ("file_open", 4), ("file_close", 1),
      ("read", 2), ("read", 3), ("write", 2), ("flush", 1), ("endfile", 1)] do
    let function := operator == "endfile"
    let id ← declare scope (.identifier (.basic operator)) (if function then .function_ else .procedure) origin
    let layout := if function then Units.ImplicitLayout.endfile else .fileProcedure
    modify fun state => {state with index := {state.index with
      implicitOperators := state.index.implicitOperators.push {declaration := id, owner, operator, arity, layout}}}

/-- Named predefined functions share the visibility of their owning type. -/
private def indexFunctions (scope : ScopeId) (owner : DeclId)
    (profiles : List (String × Nat × Units.ImplicitLayout)) : Build Unit := do
  let decl ← (← names).getDeclaration owner
  for (operator, arity, layout) in profiles do
    let id ← declare scope (.identifier (.basic operator)) .function_ decl.origin
    modify fun state => {state with index := {state.index with
      implicitOperators := state.index.implicitOperators.push {
        declaration := id, owner, operator, arity, layout}}}

/-- Register conversion candidates in the type's own region. Resolve
array eligibility after binding its element subtype. Only STANDARD owns
the two-argument overloads and the BIT_VECTOR aliases. -/
private def indexTextConversions (scope : ScopeId) (owner : DeclId) (scalar array : Bool) : Build Unit := do
  if !scalar && !array then return
  let index := (← get).index
  let decl ← index.names.getDeclaration owner
  let standard ← if ["id:real", "id:time", "id:bit_vector", "id:universal_real",
      "id:universal_integer"].contains decl.name.key then do
      let (_, pkg) ← index.standardDeclarations
      pure ((← index.names.getDeclaration pkg).memberScope == some scope)
    else pure false
  if standard && decl.name.key.startsWith "id:universal_" then return
  let mut profiles := [("to_string", 1, Units.ImplicitLayout.toString)]
  if standard then
    match decl.name.key with
    | "id:real" => profiles := profiles ++ [("to_string", 2, .toStringDigits), ("to_string", 2, .toStringFormat)]
    | "id:time" => profiles := profiles ++ [("to_string", 2, .toStringUnit)]
    | "id:bit_vector" =>
      let aliases := ["to_hstring", "to_ostring", "to_bstring", "to_binary_string",
        "to_hex_string", "to_octal_string"]
      profiles := profiles ++ aliases.map (fun op => (op, 1, .toString))
    | _ => pure ()
  indexFunctions scope owner profiles

/-- Scalar types and discrete arrays have a binary extremum. Numeric IEEE
packages provide their own binary overloads. Their element reductions are
still predefined. The analyzer checks the rank and element type. -/
private def indexExtrema (scope : ScopeId) (owner : DeclId)
    (scalar array numericArray : Bool) : Build Unit := do
  let arities := if scalar then [2] else if !array then []
    else if numericArray then [1] else [1, 2]
  indexFunctions scope owner (arities.flatMap fun arity =>
    ["minimum", "maximum"].map fun name => (name, arity, .extremum))

private def addImplicitOperators (scope : ScopeId) (owner : DeclId) (tree : CST.Tree) : Build Unit := do
  if (View.child? .accessType tree).isSome then
    let origin := (← (← names).getDeclaration owner).origin
    let id ← declare scope (.identifier (.basic "deallocate")) .procedure origin
    modify fun state => {state with index := {state.index with
      implicitOperators := state.index.implicitOperators.push {
        declaration := id, owner, operator := "deallocate", arity := 1, layout := .deallocate}}}
  if View.hasToken "file" tree then indexFileOperations scope owner
  -- The IEEE aliases TO_BSTRING and TO_BINARY_STRING refer to the
  -- implicit TO_STRING declared alongside the two logic types.
  let index := (← get).index
  let ownerDecl ← index.names.getDeclaration owner
  let bitArray := ["id:signed", "id:unsigned"].contains ownerDecl.name.key &&
    index.numericBitPackage?.any (fun id => index.names.declarations[id.index]?.any (·.memberScope == some scope))
  let fixed := ["id:unresolved_ufixed", "id:unresolved_sfixed"].contains ownerDecl.name.key &&
    index.fixedTemplate?.any fun id => index.names.declarations[id.index]?.any
      (·.origin.source == ownerDecl.origin.source)
  let floating := ownerDecl.name.key == "id:unresolved_float" &&
    index.floatTemplate?.any fun id => index.names.declarations[id.index]?.any
      (·.origin.source == ownerDecl.origin.source)
  let numericArray := fixed || floating || bitArray || ["id:unresolved_signed", "id:unresolved_unsigned"].contains ownerDecl.name.key &&
    index.numericPackage?.any (fun id => index.names.declarations[id.index]?.any (·.memberScope == some scope))
  let logic := ["id:std_ulogic", "id:std_ulogic_vector"].contains ownerDecl.name.key &&
    index.logicPackage?.any (fun id => index.names.declarations[id.index]?.any (·.memberScope == some scope))
  let standardBit ← if ["id:bit", "id:bit_vector"].contains ownerDecl.name.key then do
      let (_, standard) ← index.standardDeclarations
      pure ((← index.names.getDeclaration standard).memberScope == some scope)
    else pure false
  let numeric := (View.child? .rangeType tree).isSome
  let array := (View.child? .arrayType tree).isSome
  let enumeration := (View.child? .enumerationType tree).isSome
  let scalar := enumeration || numeric
  indexTextConversions scope owner scalar (array && !fixed && !floating)
  let comparison := ["=", "/=", "<", "<=", ">", ">="]
  let equalOnly := ["=", "/="]
  let comparable := tree.kind? == some .interfaceType || scalar || array || (View.child? .recordType tree).isSome || (View.child? .accessType tree).isSome
  let mut specs : List (String × Nat × Units.ImplicitLayout) := []
  -- Both numeric packages explicitly replace all six array comparisons.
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
  indexExtrema scope owner scalar array numericArray
  if (logic || standardBit) && enumeration then
    specs := specs ++ ["?=", "?/=", "?<", "?<=", "?>", "?>="].map (·, 2, .matching)
  if array && !numericArray then
    specs := specs ++ ["?=", "?/="].map (·, 2, .matching)
    if !logic then
      specs := specs ++ ["sll", "srl", "sla", "sra", "rol", "ror"].map (·, 2, .shift) ++
        ["and", "or", "nand", "nor", "xor", "xnor"].map (·, 1, .reduction)
  if numeric then
    specs := specs ++ ["+", "-", "*", "/", "mod", "rem"].map (fun op => (op, 2, .same)) ++
      ["+", "-", "abs"].map (fun op => (op, 1, .same)) ++ [("**", 2, .exponent)]
    for layout in [.integerLeft, .integerRight, .realLeft, .realRight] do
      specs := specs ++ [("*", 2, layout)]
    specs := specs ++ [("/", 2, .integerRight), ("/", 2, .realRight), ("/", 2, .ratio)]
  if array then
    specs := specs ++ [("&", 2, .same), ("&", 2, .elementLeft), ("&", 2, .elementRight),
      ("&", 2, .elementPair)]
  if (array && !bitArray) || scalarLogic then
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
  -- Repeating the primary's library clauses has no effect (§13.2).
  -- Rebinding them here would hide an entity declaration named WORK.
  if header.kind == .context_ && !(View.nodes header.context).isEmpty then
    raise header.origin .invalidBinding "a context declaration requires an empty context clause"
  if header.kind != .context_ && declaration != standard && header.primary.isNone then
    bindLibrary contextScope (.basic "std") std
    bindLibrary contextScope (.basic "work") header.library
  if declaration != standard && header.kind != .context_ then
    if !(← get).index.externalPackages.contains standard then
      discard (indexUnit standard stack)
      dependencies := dependencies ++ [standard]
    let env ← names
    let some standardScope := (← env.getDeclaration standard).memberScope
      | raise header.origin .invalidCore "missing STANDARD interface"
    setNames (← env.use contextScope (.all standardScope))
  -- MATH_REAL is a private dependency of the reference body. Its
  -- logarithms are unnecessary for exact binary scaling in Lean.
  let arithmeticBody := header.kind == .packageBody &&
    (← get).index.isArithmeticBody header.origin.source header.primary
  unless arithmeticBody do
    dependencies := dependencies ++ (← contextItems contextScope header.library header.origin.source header.context stack)
  let instantiate := header.kind == .packageInstance && (← get).specialize
  let mut contextScope := contextScope
  let mut scope := contextScope
  if !instantiate then
    -- A design unit can qualify a declaration hidden in a nested region.
    if [.entity, .architecture, .package_, .configuration].contains header.kind then
      let name ← headerName header
      let env ← names
      -- A secondary unit does not hide an interface declaration of its primary.
      unless header.kind == .architecture && env.scopes[parent.index]!.declarations.any
          (fun id => env.declarations[id.index]!.name.key == name.key) do
        setNames (← env.bindDirect contextScope name declaration)
    scope ← openRegion (scopeKind header.kind) contextScope
    setMembers declaration scope
  let index := (← get).index
  if let some (_, caller, source, site) := (← get).entitySites.find? (·.1 == declaration) then
    dependencies := dependencies ++ (← bindGenerics scope header.origin.source header.tree
      caller source site stack true)
    dependencies := dependencies ++ (← indexRegion scope header.library header.origin.source
      (Generics.contents header.tree) stack)
  else if let some mapping := (← get).rootMap.filter (fun m =>
      header.kind == .entity &&
      index.names.declarations[declaration.index]!.name.key == (Designator.identifier (.basic m.entity)).key &&
      index.libraries.any (fun l => l.declaration == header.library && l.name.key == m.library.toLower)) then
    unless (View.child? .genericClause header.tree).isSome do
      raise header.origin .typeMismatch "top entity has no generic clause"
    let site ← match parseGenericActuals mapping.actuals with
      | .ok tree => pure tree
      | .error e => raise header.origin .typeMismatch s!"invalid top generic map at byte {e.offset}: {e.message}"
    let source := index.sources.size
    let caller ← openRegion .context_ contextScope
    modify fun s => {s with rootMap := none, index := {s.index with
      rootSite := some (caller, source)
      sources := s.index.sources.push {name := "<generic-map>", tree := site}}}
    dependencies := dependencies ++ (← bindGenerics scope header.origin.source header.tree
      ((← names).point caller) source site stack true true)
    dependencies := dependencies ++ (← indexRegion scope header.library header.origin.source
      (Generics.contents header.tree) stack)
  else if (← get).specialize && header.kind == .entity && Generics.requiresBinding header.tree then
    modify fun state => {state with index := {state.index with
      templates := declaration :: state.index.templates}}
    dependencies := dependencies ++ (← indexRegion scope header.library header.origin.source header.tree stack)
  else if instantiate then
    let point := (← names).point contextScope
    dependencies := dependencies ++ (← linkPackage point header.origin.source declaration header.tree stack)
    let (members, imports) ← instantiatePackage declaration point header.origin.source header.tree stack
    scope := members
    contextScope := ((← names).scopes[scope.index]!).parent.getD contextScope
    dependencies := dependencies ++ imports
  else if header.kind == .packageBody && index.isMathRealBody header.origin.source header.primary then
    -- UNIFORM runs directly from its quoted procedure. The pure functions
    -- use bounded binary64 operations instead of iterative rational series.
    let [uniform] := (View.children .subprogramBody header.tree).filter (View.hasToken "procedure")
      | raise header.origin .invalidCore "expected a single MATH_REAL procedure"
    dependencies := dependencies ++ (← indexRegion scope header.library header.origin.source
      (.node .packageBody [uniform]) stack)
  else if header.kind == .packageBody && (arithmeticBody || index.isLogicBody header.origin.source header.primary ||
      index.isNumericBody header.origin.source header.primary ||
      index.isNumericBitBody header.origin.source header.primary) then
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
    unless (← get).index.packageVisible id point.scope do
      raise origin .typeMismatch "cannot select members of an uninstantiated package"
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
  unless header.kind == .package_ && Generics.uninstantiated header.tree do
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
    (entity : Bool := false) (root : Bool := false) :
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
      let id ← declare scope name .generic_ origin (some tree)
      if root then
        if let some actual := formal.actual then
          modify fun s => {s with index := {s.index with
            actuals := s.index.actuals.push {declaration := id, point := caller, tree := actual}}}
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
          genericChecks := s.index.genericChecks ++ (required.zip supplied).toArray.map fun (a, b) =>
            {scope := caller.scope, required := a, supplied := b}}}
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
  if let some body := body.filter (fun b => !state.index.isArithmeticBody b.origin.source b.primary) then
    let privateScope ← if let some nested := state.index.nestedBodies.find? (·.declaration == link.template) then
        nestedBodyScope nested.site id scope true
      else do
        let context ← openRegion .context_ scope
        deps := deps ++ (← contextItems context template.library body.origin.source body.context stack)
        openRegion .packageBody context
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
      if let some formal := View.child? .interfaceType item then
        let id ← declare scope (← declaredName source formal) .type_ (View.origin source formal) (some formal)
        addImplicitOperators scope id formal
        continue
      if let some formal := View.child? .interfaceSubprogram item then
        let kind := if View.hasToken "function" formal then DeclKind.function_ else .procedure
        let id ← declare scope (← declaredName source formal) kind (View.origin source formal) (some formal)
        let parameters ← openRegion .subprogram scope
        setMembers id parameters
        dependencies := dependencies ++ (← addInterface parameters source formal .parameter stack)
        continue
      if let some formal := View.child? .interfacePackage item then
        let point := (← names).point scope
        let id ← declare scope (← declaredName source formal) .package_
          (View.origin source formal) (some formal)
        dependencies := dependencies ++ (← linkPackage point source id formal stack)
        let index := (← get).index
        if (← get).specialize then
          let some link := index.packageLinks.find? (·.declaration == id)
            | raise (View.origin source formal) .invalidCore "missing package template"
          let some members := (← index.names.getDeclaration link.template).memberScope
            | raise (View.origin source formal) .invalidBinding "missing formal package members"
          setMembers id members
        else setMembers id (← openRegion .package_ scope)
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
    if tree.kind? == some .contextDecl && (View.children .name clause).any
        (fun name => name.tokens.head?.any (·.canonical == "work")) then
      raise (View.origin source clause) .invalidBinding "WORK cannot be named inside a context declaration"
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
          unless (← get).index.packageVisible id scope do
            raise (View.origin source name) .typeMismatch "cannot use an uninstantiated package"
          unless [.package_, .library].contains declaration.kind do
            raise (View.origin source name) .unknownPackage "use .all requires a library or package"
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
      -- A package or subprogram header may supply its own map. A block
      -- binds its nonobject actuals here and retains per-instance values.
      let block := tree.kind? == some .blockStmt
      if (← get).specialize && ((block && Generics.requiresBinding tree) ||
          (!block && (View.child? .genericMap tree).isSome)) then
        let env ← names
        let region := env.scopes[scope.index]!
        let caller : Point := {scope := region.parent.getD scope, before := region.parentBefore}
        dependencies := dependencies ++ (← bindGenerics scope source tree caller source tree stack block)
      else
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

/-- A nested body sees the preceding declarations of the enclosing body
and the members of its own specification. The overlay binds the original
declaration IDs without exposing any private names to clients. -/
private partial def nestedBodyScope (site : Point) (id : DeclId) (members : ScopeId)
    (specialized : Bool) : Build ScopeId := do
  let env ← names
  let spec := env.scopes[members.index]!
  let context ← openRegion .context_ site.scope
  -- A later instantiation must still see the enclosing body as it was
  -- at the template's definition, including the same private names.
  if specialized then
    let current ← names
    let scopes := current.scopes.modify context.index fun s => {s with parentLimit := some site.before}
    setNames {current with scopes}
  for member in spec.declarations do
    setNames (← (← names).bindDirect context env.declarations[member.index]!.name member)
  for binding in spec.directBindings do
    setNames (← (← names).bindDirect context binding.name binding.target)
  for clause in spec.uses do
    setNames (← (← names).use context clause.target clause.origin)
  let scope ← openRegion .packageBody context
  modify fun s => {s with index.nestedBodies := s.index.nestedBodies.push {declaration := id, site, scope, specialized}}
  return scope

/-- Open a nested package or attach its body to the existing member scope. -/
private partial def indexLocalPackage (scope : ScopeId) (library : DeclId) (source : Nat)
    (tree : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  let origin := View.origin source tree
  if tree.kind? == some .packageDecl then
    let id ← declare scope (← declaredName source tree) .package_ origin (some tree)
    if Generics.uninstantiated tree then
      let header : Header := {
        kind := .package_, declaration := id, library, tree, origin, context := .node .contextClause []}
      modify fun s => {s with localPackages := (header, scope) :: s.localPackages}
    let members ← openRegion .package_ scope
    setMembers id members
    return ← indexRegion members library source tree stack
  let [id] ← (← names).lookup ((← names).point scope) (← declaredName source tree)
    | raise origin .unresolvedName "missing nested package declaration"
  let pkg ← (← names).getDeclaration id
  let owner := (← get).index.packageSpecification? scope
  unless pkg.kind == .package_ && (pkg.scope == scope || owner == some pkg.scope) do
    raise origin .invalidBinding "expected a local package declaration"
  if (← get).localPackages.any (·.1.declaration == id) then
    if (← get).localPackages.any (·.1.primary == some id) then
      raise origin .duplicate "duplicate nested generic package body"
    let header : Header := {
      kind := .packageBody, declaration := id, primary := some id, library, tree, origin,
      context := .node .contextClause []}
    modify fun s => {s with localPackages := s.localPackages ++ [(header, scope)]}
  let some parent := pkg.memberScope | raise origin .invalidBinding "missing package scope"
  let body ← if pkg.scope == scope then openRegion .packageBody parent else do
    if (← get).index.nestedBodies.any (·.declaration == id) then
      raise origin .duplicate "duplicate nested package body"
    nestedBodyScope ((← names).point scope) id parent false
  return ← indexRegion body library source tree stack

/-- Register a generic subprogram and keep completion parameters private. -/
private partial def indexSubprogramTemplate (scope : ScopeId) (library : DeclId) (source : Nat)
    (tree : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  let origin := View.origin source tree
  let name ← declaredName source tree
  let env ← names
  let mut completion := none
  if tree.kind? == some .subprogramBody then
    for id in ← env.lookup (env.point scope) name do
      let previous ← env.getDeclaration id
      if previous.kind != .subprogramTemplate then continue
      if previous.scope != scope && env.scopes[scope.index]!.kind != .packageBody then continue
      let state ← get
      let some spec := state.index.declarations.find? (·.declaration == id)
        | raise origin .invalidCore "missing generic subprogram specification"
      if spec.tree.kind? != some .subprogramDecl then continue
      let header := spec.tree.tokens.dropLast.map (·.canonical)
      if (tree.tokens.take header.length).map (·.canonical) != header then continue
      if state.completions.any (·.1 == id) then
        raise origin .duplicate "duplicate generic subprogram body"
      modify fun s => {s with
        completions := (id, scope, source, tree) :: s.completions
        index := {s.index with completedTemplates := id :: s.index.completedTemplates}}
      completion := some id
      break
  -- A completion has a private parameter region. Keep only the public
  -- specification visible to instantiation at the original call sites.
  let registry ← if completion.isSome then openRegion .secondaryUnits scope else pure scope
  let id ← declare registry name .subprogramTemplate origin (some tree)
  let members ← openRegion .subprogram registry
  setMembers id members
  return ← indexRegion members library source tree stack

/-- Bind generic actuals in the caller and index the body in its defining region. -/
private partial def instantiateSubprogram (scope : ScopeId) (library : DeclId) (source : Nat)
    (tree : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  let origin := View.origin source tree
  let caller := (← names).point scope
  let label ← View.required source .name tree
  let (candidates, deps) ← resolveParts caller (← selectedParts source label) stack origin
  let index := (← get).index
  let options := candidates.filter fun id =>
    index.names.declarations[id.index]!.kind == .subprogramTemplate &&
    (View.child? .signature tree).all (Generics.matchesSignature index id caller)
  let [target] := options
    | if options.isEmpty then raise origin .typeMismatch "no generic subprogram matches the signature"
      else raise origin .ambiguous "generic subprogram name is not unique"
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
  setNames (← (← names).bindDirect members d.name id)
  let bindings ← bindGenerics members file definition caller source tree stack
  let imports ← indexRegion members library file body stack
  modify fun s => {s with expanding := state.expanding}
  return deps ++ bindings ++ imports

/-- Enter implicit operations, literals, record fields and physical units in their owning scopes. -/
private partial def indexTypeMembers (scope : ScopeId) (source : Nat) (tree : CST.Tree)
    (declared : List DeclId) : Build Unit := do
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

/-- Index ordinary named declarations at a shared visibility point for all names in a list. -/
private partial def indexNamedDeclaration (scope : ScopeId) (library : DeclId) (source : Nat)
    (tree : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  let origin := View.origin source tree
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
    | some .groupTemplate => pure .groupTemplate
    | some .groupDecl => pure .group_
    | some .componentDecl => pure .component
    | some .subprogramDecl | some .subprogramBody =>
      pure (if View.hasToken "function" tree then .function_ else .procedure)
    | some .packageDecl | some .packageBody | some .packageInstantiation =>
      raise origin .unsupported "unbound catalog package declaration"
    | _ => raise origin .unsupported s!"cannot index declaration {repr tree.kind?}"
  let beforeDecl := (← names).point scope
  let declared ← if let some identifiers := View.child? .identifierList tree then
    let names := (View.identifiers identifiers).map Designator.identifier
    let during := {beforeDecl with hidden := names.map (·.key)}
    names.mapM fun name => declare scope name kind origin (some tree) (some during)
  else do
    let id ← declare scope (← declaredName source tree) kind origin (some tree) (some beforeDecl)
    pure [id]
  let mut dependencies := []
  if kind == .component || kind == .function_ || kind == .procedure then
    let childScope ← openRegion (if kind == .component then .component else .subprogram) scope
    for id in declared do setMembers id childScope
    dependencies := dependencies ++ (← indexRegion childScope library source tree stack)
  if kind == .type_ then indexTypeMembers scope source tree declared
  return dependencies

/-- Index the public interface once. A body can appear in the associated
package body, whose private declarations remain visible to the methods. -/
private partial def indexProtected (scope : ScopeId) (library : DeclId) (source : Nat)
    (tree region : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  let name ← declaredName source tree
  let origin := View.origin source tree
  if !View.hasToken "body" region then
    let id ← declare scope name .type_ origin (some tree)
    let members ← openRegion .protected_ scope
    setMembers id members
    return ← indexRegion members library source region stack
  let env ← names
  let id ← env.lookupOne (env.point scope) name
  let d ← env.getDeclaration id
  let some members := d.memberScope | raise origin .invalidBinding "missing protected type declaration"
  unless d.kind == .type_ && env.scopes[members.index]!.kind == .protected_ &&
      (d.scope == scope || env.scopes[scope.index]!.kind == .packageBody) do
    raise origin .invalidBinding "protected body must complete a type in its declarative region"
  if ((← get).index.protectedBodies.lookup id).isSome then
    raise origin .duplicate "duplicate protected type body"
  let implementation ← openRegion .protected_ scope
  for method in env.scopes[members.index]!.declarations do
    setNames (← (← names).bindDirect implementation env.declarations[method.index]!.name method)
  modify fun state => {state with index.protectedBodies := (id, implementation) :: state.index.protectedBodies}
  indexRegion implementation library source region stack

/-- Record specifications at their point of appearance and delegate declarations by kind. -/
private partial def indexDeclaration (scope : ScopeId) (library : DeclId) (source : Nat)
    (tree : CST.Tree) (stack : List DeclId) : Build (List DeclId) := do
  if let some region := View.child? .protectedType tree then
    return ← indexProtected scope library source tree region stack
  if [some .disconnectionSpec, some .configurationSpec].contains tree.kind? then
    let site : Units.SpecificationSite := {scope, tree, visibleAt := (← names).point scope, source}
    modify fun state =>
      let index := state.index
      if tree.kind? == some .disconnectionSpec then
        {state with index := {index with disconnectionSites := index.disconnectionSites.push site}}
      else
        {state with index := {index with configurationSites := index.configurationSites.push site}}
    return []
  let origin := View.origin source tree
  if tree.kind? == some .packageInstantiation && (← get).specialize then
    let point := (← names).point scope
    let id ← declare scope (← declaredName source tree) .package_ origin (some tree)
    let deps ← linkPackage point source id tree stack
    let (_, imports) ← instantiatePackage id point source tree stack
    return deps ++ imports
  if [some .packageDecl, some .packageBody].contains tree.kind? then
    return ← indexLocalPackage scope library source tree stack
  if [some .subprogramDecl, some .subprogramBody].contains tree.kind? then
    if Generics.uninstantiated tree then
      return ← indexSubprogramTemplate scope library source tree stack
    if View.hasToken "new" tree then
      return ← instantiateSubprogram scope library source tree stack
  return ← indexNamedDeclaration scope library source tree stack

/-- Type one candidate entity in the private component scope. Preserve
the original instantiation source separately from the configuration file. -/
private partial def specializeCandidate (scope : ScopeId) (tree : CST.Tree) (instanceSource : Nat)
    (stack : List DeclId) (component : Option DeclId) (point : Point) (interfaceTree : CST.Tree)
    (id : DeclId) (source : Nat) (indication : Option CST.Tree) (configuredAt : Option Origin) : Build Unit := do
  let state ← get
  let mut request := tree
  let mut interfaceTree := interfaceTree
  let mut entityMap := none
  let some header := state.headers.find? (·.declaration == id) | return
  unless header.kind == .entity do return
  if !Generics.requiresBinding header.tree then
    if component.isSome then
      let objectMap ← Generics.objectMap instanceSource interfaceTree tree
      entityMap := indication.bind (View.child? .genericMap)
      let binding : Units.EntityBinding :=
        {scope, tree, original := id, entity := id, component, objectMap, indication, entityMap, configuredAt}
      modify fun s => {s with index := {s.index with
        entityBindings := s.index.entityBindings.push binding}}
    return
  if let some binding := indication.filter (fun b => (View.child? .genericMap b).isSome) then
    request := binding
    entityMap := some (← Generics.objectMap source header.tree binding)
  else if component.isSome then
    -- The default binding relates formals by name, independently of position.
    let clause ← View.required header.origin.source .genericClause header.tree
    let formals ← Generics.associate source clause (.node .instantiation [])
    let arguments := formals.map fun f => CST.Tree.node .association
      [.node .expression [.node .name [.token f.token]]]
    request := .node .instantiation [.node .genericMap [.node .associationList arguments]]
  else interfaceTree := header.tree
  if state.expanding.contains id then
    raise (View.origin source tree) .cyclicDependency "recursive generic entity instantiation"
  let registry ← openRegion .secondaryUnits ⟨0⟩
  let entity ← declare registry (← headerName header) .entity header.origin (some header.tree)
  let objectMap ← Generics.objectMap instanceSource interfaceTree tree
  let binding : Units.EntityBinding :=
    {scope, tree, original := id, entity, component, objectMap, indication, entityMap, configuredAt}
  modify fun s => {s with
    headers := s.headers.push {header with declaration := entity}
    expanding := id :: s.expanding
    entitySites := (entity, point, source, request) :: s.entitySites
    index := {s.index with entityBindings := s.index.entityBindings.push binding}}
  discard (indexUnit entity stack)
  let secondary ← openRegion .secondaryUnits ⟨0⟩
  for arch in state.headers do
    if arch.primary != some id then continue
    let decl ← declare secondary (← headerName arch) .architecture arch.origin (some arch.tree)
    modify fun s => {s with headers := s.headers.push {arch with declaration := decl, primary := some entity}}
    discard (indexUnit decl stack)
  modify fun s => {s with expanding := state.expanding, entitySites := state.entitySites}

/-- Collect entity aspects of separately analyzed configurations for
this architecture. Label and block precedence still belongs to elaboration.
Each candidate must use the actual types of this particular instance. -/
private partial def configurationCandidates (caller : Point) (library : DeclId) (stack : List DeclId)
    (component : Designator) (label : Option DeclId) : Build (List (DeclId × CST.Tree × Origin)) := do
  let state ← get
  let env := state.index.names
  let some arch := state.headers.find? (fun h => h.kind == .architecture && stack.contains h.declaration)
    | return []
  let some entity := arch.primary | return []
  let mut candidates := []
  for header in state.headers do
    if header.kind != .configuration || header.library != library then continue
    let some top := (View.child? .name header.tree).bind (·.tokens.head?) | continue
    if (Designator.ofToken top).key != env.declarations[entity.index]!.name.key then continue
    let some block := View.child? .blockConfiguration header.tree | continue
    let some root := (View.child? .instantiationList block).bind (·.tokens.head?) | continue
    if (Designator.ofToken root).key != env.declarations[arch.declaration.index]!.name.key then continue
    for item in block.find .componentConfiguration do
      let some name := (View.child? .name item).bind (·.tokens.getLast?) | continue
      if (Designator.ofToken name).key != component.key then continue
      let some list := View.child? .instantiationList item | continue
      unless View.hasToken "all" list || View.hasToken "others" list || label.any (fun id =>
          list.tokens.any fun t => (Designator.ofToken t).key == env.declarations[id.index]!.name.key) do continue
      let some binding := View.child? .bindingIndication item | continue
      unless View.hasToken "entity" binding do continue
      let some aspect := View.child? .name binding | continue
      let path := (aspect.tokens.takeWhile (·.text != "(")).filterMap fun t =>
        if t.text == "." then none else some (Designator.ofToken t)
      let .ok [target] := env.resolveSelected caller path | continue
      candidates := (target, binding, View.origin header.origin.source item) :: candidates
  return candidates.reverse

/-- Give an entity or component instance its own typed interface and architectures.
Private headers keep the original spelling for diagnostics without introducing
a second publicly visible homograph in the logical library. -/
private partial def specializeEntity (scope : ScopeId) (source : Nat) (tree : CST.Tree)
    (stack : List DeclId) (library : DeclId) (label : Option DeclId) : Build Unit := do
  let state ← get
  let caller := state.index.names.point scope
  let name ← View.required source .name tree
  let parts := (name.tokens.takeWhile (·.text != "(")).filterMap fun token =>
    if token.text == "." then none else some (Designator.ofToken token)
  let .ok [original] := state.index.names.resolveSelected caller parts | return
  let d ← state.index.names.getDeclaration original
  let mut component := none
  let mut indication := none
  let mut point := caller
  let mut id := some original
  let mut interfaceTree := tree
  if d.kind == .component then
    let some site := state.index.declarations.find? (·.declaration == original) | return
    unless Generics.requiresBinding site.tree do return
    interfaceTree := site.tree
    let mut bound := none
    for rule in state.index.configurationSites do
      if rule.scope != scope then continue
      let some componentName := View.child? .name rule.tree | continue
      let .ok [target] := state.index.names.resolveSelected caller
        (← selectedParts source componentName) | continue
      if target != original then continue
      let list ← View.required source .instantiationList rule.tree
      unless View.hasToken "all" list || (View.hasToken "others" list && bound.isNone) ||
          label.any (fun key => list.tokens.any fun token =>
            (Designator.ofToken token).key == state.index.names.declarations[key.index]!.name.key) do
        continue
      let some binding := View.child? .bindingIndication rule.tree | continue
      indication := some binding
      let some aspect := View.child? .name binding | continue
      let path := (aspect.tokens.takeWhile (·.text != "(")).filterMap fun token =>
        if token.text == "." then none else some (Designator.ofToken token)
      let .ok [entity] := state.index.names.resolveSelected caller path | continue
      bound := some entity
    let defaultHeader := state.headers.find? fun h => h.library == library &&
      h.kind == .entity && state.index.names.declarations[h.declaration.index]!.name.key == d.name.key
    id := bound.orElse (fun _ => defaultHeader.map (·.declaration))
    let registry ← openRegion .secondaryUnits ⟨0⟩
    let privateId ← declare registry d.name .component d.origin (some site.tree)
    let members ← openRegion .component d.scope
    setMembers privateId members
    discard (bindGenerics members d.origin.source site.tree caller source tree stack true)
    discard (indexRegion members library d.origin.source (Generics.contents site.tree) stack)
    point := (← names).point members
    component := some privateId
  if let some target := id then
    specializeCandidate scope tree source stack component point interfaceTree target source indication none
  if component.isSome && indication.isNone then
    for (target, aspect, origin) in ← configurationCandidates caller library stack d.name label do
      specializeCandidate scope tree source stack component point interfaceTree target origin.source
        (some aspect) (some origin)
  if component.isSome && !(← get).index.entityBindings.any (fun b => b.scope == scope && b.tree == tree) then
    raise (View.origin source tree) .invalidBinding "generic component has no binding entity"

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
    if body.kind? == some .instantiation && (← get).specialize then
      specializeEntity scope source body stack library label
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
  let units ← activeUnits files
  for secondary in [false, true] do
    for unit in units do
      if unit.kind.secondary == secondary then addHeader unit
  for header in (← get).headers do
    let _ ← indexUnit header.declaration []
    pure ()

/-- Use the same validation and source numbering for both environments. -/
private def run (files : List SourceFile) (prelude : Prelude)
    (rootMap : Option Units.RootMap := none) : Result Units.Index := do
  let initial : State := {rootMap, index := {sources := files.toArray, names := {}}}
  let (_, state) ← (build files prelude).run initial
  if let some m := state.rootMap then
    errorAt {} .unresolvedName s!"no entity for generic map on {m.library}.{m.entity}"
  state.index.validate
  return state.index

end UnitIndex

/-- Append the predefined package so source IDs in the user's list remain stable.
The indexer follows dependencies before analyzing each consumer. -/
def indexFiles (files : List SourceFile) (rootMap : Option Units.RootMap := none) : Result Units.Index := do
  let tokens := files.flatMap fun file => file.tree.tokens.map (·.canonical)
  let bitContext := tokens.contains "ieee_bit_context"
  let stdContext := tokens.contains "ieee_std_context"
  let bitUnsigned := tokens.contains "numeric_bit_unsigned"
  let stdUnsigned := tokens.contains "numeric_std_unsigned"
  let bit := bitContext || bitUnsigned || tokens.contains "numeric_bit"
  let complex := tokens.contains "math_complex"
  let floating := tokens.contains "float_pkg" || tokens.contains "float_generic_pkg"
  let fixed := floating || tokens.contains "fixed_pkg" || tokens.contains "fixed_generic_pkg"
  let numeric := fixed || stdContext || stdUnsigned || tokens.contains "numeric_std"
  let logic := numeric || tokens.contains "std_logic_1164"
  -- Preserve the catalog order and import only the dependencies of referenced
  -- packages. The unsigned wrapper bodies import their own arithmetic package.
  let packages := Standard.sources.filter fun file => match file.name with
    | "std/v08/standard.vhdl" => true
    | "std/v08/textio.vhdl" => bit || logic || tokens.contains "textio"
    | "ieee2008/std_logic_1164.vhdl" | "ieee2008/std_logic_1164-body.vhdl" => logic
    | "ieee2008/std_logic_textio.vhdl" => tokens.contains "std_logic_textio"
    | "ieee2008/numeric_std.vhdl" | "ieee2008/numeric_std-body.vhdl" => numeric
    | "ieee2008/numeric_bit.vhdl" | "ieee2008/numeric_bit-body.vhdl" => bit
    | "ieee2008/numeric_bit_unsigned.vhdl" | "ieee2008/numeric_bit_unsigned-body.vhdl" => bitUnsigned
    | "ieee2008/numeric_std_unsigned.vhdl" | "ieee2008/numeric_std_unsigned-body.vhdl" => stdUnsigned
    | "ieee2008/math_real.vhdl" | "ieee2008/math_real-body.vhdl" => complex || tokens.contains "math_real"
    | "ieee2008/math_complex.vhdl" | "ieee2008/math_complex-body.vhdl" => complex
    | "ieee2008/fixed_float_types.vhdl" => fixed || tokens.contains "fixed_float_types"
    | "ieee2008/fixed_generic_pkg.vhdl" | "ieee2008/fixed_generic_pkg-body.vhdl" => fixed
    | "ieee2008/fixed_pkg.vhdl" => tokens.contains "fixed_pkg" || tokens.contains "float_pkg"
    | "ieee2008/float_generic_pkg.vhdl" | "ieee2008/float_generic_pkg-body.vhdl" => floating
    | "ieee2008/float_pkg.vhdl" => tokens.contains "float_pkg"
    | "ieee2008/ieee_bit_context.vhdl" => bitContext
    | "ieee2008/ieee_std_context.vhdl" => stdContext
    | _ => false
  UnitIndex.run (files ++ packages) .builtin rootMap

/-- Index the embedded standard library and its consumers without installing synthetic
packages. The input must include the quoted STANDARD tree in STD. Its file name and
position are immaterial. The resulting index records source declarations and pending
profiles and bodies. Use `Semantic.analyzeIndex` to check the declarations. -/
def indexStandardFiles (files : List SourceFile) : Result Units.Index :=
  UnitIndex.run files .quoted

end LeanVHDL.ResolvedCore
