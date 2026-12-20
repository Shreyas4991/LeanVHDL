/-
Copyright (c) 2026 CircleanN Authors.
Authors: CircleanN Authors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Units
import LeanVHDL.ResolvedCore.Prelude
import LeanVHDL.ResolvedCore.SourceView

namespace LeanVHDL.ResolvedCore
open VHDLFrontEnd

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

private def makePrelude (registry : ScopeId) : Build Unit := do
  let std ← addLibrary registry (.basic "std")
  let ieee ← addLibrary registry (.basic "ieee")
  let mut packages : List (String × ScopeId) := []
  for package in Standard.packages.push ⟨"std.env", false⟩ do
    let [library, name] := package.name.splitOn "." | raise {} .invalidCore "invalid prelude package name"
    let library ← getLibrary library {}
    let id ← declare library.scope (.identifier (.basic name)) .package_ {}
    let scope ← openRegion .package_ ⟨0⟩
    setMembers id scope
    packages := packages ++ [(package.name, scope)]
    modify fun state => {state with index := {state.index with externalPackages := state.index.externalPackages ++ [id]}}
  let some (_, environmentScope) := packages.find? (fun (name,_) => name == "std.env") | raise {} .invalidCore "missing environment package"
  for name in ["finish","stop"] do
    for parameters in [[],[Standard.integer]] do
      let (_,names) ← (← names).declare environmentScope (.identifier (.basic name)) .procedure {} (.resolved {parameters,result := none})
      setNames names
  for subtype in Standard.subtypes do
    let package := if subtype.base == Standard.logic then "ieee.std_logic_1164" else "std.standard"
    let some (_, scope) := packages.find? (fun (name, _) => name == package)
      | raise {} .invalidCore "missing prelude package"
    let kind := if ["boolean", "bit", "integer", "time", "std_ulogic"].contains subtype.name then DeclKind.type_ else .subtype_
    let _ ← declare scope (.identifier (.basic subtype.name)) kind {}
  for (package, name, kind) in [
      ("std.standard", "character", DeclKind.type_), ("std.standard", "real", .type_),
      ("std.standard", "string", .type_), ("std.standard", "bit_vector", .type_),
      ("std.standard", "severity_level", .type_), ("ieee.std_logic_1164", "std_ulogic_vector", .type_),
      ("ieee.std_logic_1164", "std_logic_vector", .subtype_)] do
    let some (_, scope) := packages.find? (fun (n, _) => n == package) | raise {} .invalidCore "missing package"
    let _ ← declare scope (.identifier (.basic name)) kind {}
    pure ()
  for subprogram in Standard.subprograms do
    let some (_, scope) := packages.find? (fun (name, _) => name == subprogram.packageName)
      | raise {} .invalidCore "missing prelude package"
    let name := if ["not", "and", "nand", "or", "nor", "xor", "xnor", "=", "/=", "<", "<=", ">", ">=", "+", "-", "*", "/"].contains subprogram.name
      then Designator.operatorSymbol subprogram.name else .identifier (.basic subprogram.name)
    let (id, env) ← (← names).declare scope name .function_ {} (.resolved {
      parameters := subprogram.parameters.map (·.type), result := some subprogram.result})
    let _ := id
    setNames env
  let mut extra : List (String × String × List TypeId × TypeId) := []
  for type in ([⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩, ⟨5⟩, ⟨10⟩] : List TypeId) do
    let package := if type.index == 5 then "ieee.std_logic_1164" else "std.standard"
    for op in ["=", "/=", "<", "<=", ">", ">="] do extra := extra ++ [(package, op, [type,type], ⟨0⟩)]
  for type in ([⟨0⟩, ⟨1⟩, ⟨2⟩] : List TypeId) do
    let package := if type.index == 2 then "ieee.std_logic_1164" else "std.standard"
    for op in ["<", "<=", ">", ">="] do extra := extra ++ [(package, op, [type,type], ⟨0⟩)]
  for op in ["+", "-", "*", "/"] do extra := extra ++ [("std.standard", op, [⟨7⟩,⟨7⟩], ⟨7⟩)]
  for op in ["+", "-", "abs"] do extra := extra ++ [("std.standard", op, [⟨7⟩], ⟨7⟩)]
  extra := extra ++ [("std.standard", "abs", [⟨3⟩], ⟨3⟩), ("std.standard", "mod", [⟨3⟩,⟨3⟩], ⟨3⟩),
    ("std.standard", "rem", [⟨3⟩,⟨3⟩], ⟨3⟩), ("std.standard", "**", [⟨3⟩,⟨3⟩], ⟨3⟩),
    ("std.standard", "**", [⟨7⟩,⟨3⟩], ⟨7⟩)]
  for (type, element) in ([(⟨8⟩, ⟨6⟩), (⟨9⟩, ⟨1⟩), (⟨5⟩, ⟨2⟩)] : List (TypeId × TypeId)) do
    let package := if type.index == 5 then "ieee.std_logic_1164" else "std.standard"
    for args in [[type,type], [type,element], [element,type], [element,element]] do extra := extra ++ [(package,"&",args,type)]
    if type.index != 8 then
      for op in ["and", "or", "xor", "xnor", "nand", "nor"] do extra := extra ++ [(package,op,[type,type],type)]
      extra := extra ++ [(package,"not",[type],type)]
  for (package, op, parameters, result) in extra do
    let some (_, scope) := packages.find? (fun (name, _) => name == package) | raise {} .invalidCore "missing package"
    let (_, env) ← (← names).declare scope (.operatorSymbol op) .function_ {} (.resolved {parameters, result := some result})
    setNames env
  for (package, type, literals) in [
      ("std.standard", Standard.boolean, [Designator.identifier (.basic "false"), .identifier (.basic "true")]),
      ("std.standard", Standard.bit, [.characterLiteral '0', .characterLiteral '1']),
      ("ieee.std_logic_1164", Standard.logic, Logic.all.map (fun l => Designator.characterLiteral l.toChar))] do
    let some (_, scope) := packages.find? (fun (name, _) => name == package)
      | raise {} .invalidCore "missing enumeration package"
    for literal in literals do
      let (_, env) ← (← names).declare scope literal .enumerationLiteral {} (.resolved {result := some type})
      setNames env
  let some (_, standardScope) := packages.find? (fun (name, _) => name == "std.standard")
    | raise {} .invalidCore "missing STANDARD package"
  for unit in ["fs", "ps", "ns", "us", "ms", "sec", "min", "hr"] do
    let _ ← declare standardScope (.identifier (.basic unit)) .physicalUnit {}
    pure ()
  for code in [:256] do
    let (_, env) ← (← names).declare standardScope (.characterLiteral (Char.ofNat code)) .enumerationLiteral {}
      (.resolved {result := some ⟨6⟩})
    setNames env
  for (position, literal) in ["note", "warning", "error", "failure"].zipIdx do
    let (_, env) ← (← names).declare standardScope (.identifier (.basic position)) .enumerationLiteral {}
      (.resolved {result := some ⟨10⟩})
    let _ := literal
    setNames env
  let _ := (std, ieee)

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

private def addInterface (scope : ScopeId) (source : Nat) (tree : CST.Tree) (kind : DeclKind) : Build Unit := do
  for parameterList in View.children .parameterList tree do
    for item in View.children .interfaceDecl parameterList do
      let identifiers ← View.required source .identifierList item
      let beforeDecl := (← names).point scope
      for token in identifiers.tokens do
        if token.kind == .identifier || token.kind == .extendedIdentifier then
          let _ ← declare scope (Designator.ofToken token) kind (View.origin source item) (some item) (some beforeDecl)
          pure ()

private def addImplicitOperators (scope : ScopeId) (owner : DeclId) (tree : CST.Tree) : Build Unit := do
  let comparison := ["=", "/=", "<", "<=", ">", ">="]
  let equalOnly := ["=", "/="]
  let numeric := (View.child? .rangeType tree).isSome
  let array := (View.child? .arrayType tree).isSome
  let scalar := (View.child? .enumerationType tree).isSome || numeric
  let comparable := scalar || array || (View.child? .recordType tree).isSome || (View.child? .accessType tree).isSome
  let mut specs : List (String × Nat × Units.ImplicitLayout) := []
  if comparable then
    specs := (if scalar || array then comparison else equalOnly).map (fun op => (op, 2, .comparison))
  if numeric then
    specs := specs ++ ["+", "-", "*", "/", "mod", "rem"].map (fun op => (op, 2, .same)) ++
      ["+", "-", "abs"].map (fun op => (op, 1, .same)) ++ [("**", 2, .exponent)]
    for layout in [.integerLeft, .integerRight, .realLeft, .realRight] do
      specs := specs ++ [("*", 2, layout)]
    specs := specs ++ [("/", 2, .integerRight), ("/", 2, .realRight), ("/", 2, .ratio)]
  if array then
    specs := specs ++ [("&", 2, .same), ("&", 2, .elementLeft), ("&", 2, .elementRight), ("&", 2, .elementPair)] ++
      ["and", "or", "nand", "nor", "xor", "xnor"].map (fun op => (op, 2, .same)) ++ [("not", 1, .same)]
  for (operator, arity, layout) in specs do
    let id ← declare scope (.operatorSymbol operator) .function_ (← (← names).getDeclaration owner).origin
    modify fun state => {state with index := {state.index with implicitOperators := state.index.implicitOperators.push {declaration := id, owner, operator, arity, layout}}}

mutual

private partial def indexUnit (declaration : DeclId) (stack : List DeclId) : Build Units.IndexedUnit := do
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
  let std ← getLibrary "std" header.origin
  bindLibrary contextScope (.basic "std") std.declaration
  bindLibrary contextScope (.basic "work") header.library
  -- STANDARD is implicitly use-visible in every compilation unit.
  let env ← names
  let [standard] ← env.selectMember std.declaration (.identifier (.basic "standard"))
    | raise header.origin .invalidCore "missing STANDARD package"
  let some standardScope := (← env.getDeclaration standard).memberScope
    | raise header.origin .invalidCore "missing STANDARD interface"
  setNames (← (← names).use contextScope (.all standardScope))
  dependencies := dependencies ++ (← contextItems contextScope header.library header.origin.source header.context stack)
  let scope ← openRegion (scopeKind header.kind) contextScope
  setMembers declaration scope
  if header.kind == .packageInstance then
    raise header.origin .unsupported "generic package instantiation requires generic semantic analysis"
  if header.kind == .context_ then
    dependencies := dependencies ++ (← contextItems scope header.library header.origin.source header.tree stack)
    modify fun state => {state with index := {state.index with regions := state.index.regions.push {scope, tree := header.tree}}}
  else
    dependencies := dependencies ++ (← indexRegion scope header.library header.origin.source header.tree stack)
  let unit : Units.IndexedUnit := {
    kind := header.kind, library := header.library, declaration, primary := header.primary,
    scope, contextScope, dependencies := dependencies.eraseDups, tree := header.tree,
    context := header.context, origin := header.origin}
  modify fun state => {state with index := {state.index with units := state.index.units.push unit}}
  return unit

private partial def resolveParts (scope : ScopeId) (parts : List Designator) (stack : List DeclId)
    : Build (List DeclId) := do
  let first :: rest := parts | raise {} .unresolvedName "empty selected name"
  let env ← names
  let mut candidates ← env.lookup (env.point scope) first
  for part in rest do
    let [id] := candidates | raise {} .unresolvedName "selected-name prefix is not unique"
    let prefixDecl ← (← names).getDeclaration id
    if prefixDecl.kind != .library && prefixDecl.kind != .package_ then
      raise prefixDecl.origin .invalidBinding "use/context selected-name prefixes must denote libraries or packages"
    if (← get).headers.any (·.declaration == id) then
      let _ ← indexUnit id stack
      pure ()
    candidates ← (← names).selectMember id part
  if candidates.isEmpty then raise {} .unresolvedName "selected declaration does not exist"
  return candidates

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
        let targets ← resolveParts scope (if isAll then parts.dropLast else parts) stack
        if isAll then
          let [id] := targets | raise (View.origin source name) .ambiguous "use .all prefix is not unique"
          if (← get).headers.any (·.declaration == id) then
            let _ ← indexUnit id stack
            pure ()
          let declaration ← (← names).getDeclaration id
          if declaration.kind != .package_ then raise (View.origin source name) .unknownPackage "use .all requires a package"
          let some members := declaration.memberScope | raise (View.origin source name) .unknownPackage "package has no member scope"
          setNames (← (← names).use scope (.all members) (View.origin source name))
          dependencies := dependencies ++ [id]
        else
          for target in targets do
            setNames (← (← names).use scope (.declaration target) (View.origin source name))
          -- Record the imported package as well as the selected declarations.
          dependencies := dependencies ++ targets
    else if clause.kind? == some .contextReference then
      for name in View.children .name clause do
        let [id] ← resolveParts scope (← selectedParts source name) stack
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
    | some .genericClause => addInterface scope source child .generic_
    | some .portClause => addInterface scope source child .port
    | some .elsifBranch | some .elseBranch | some .caseAlternative =>
      -- Generate alternatives have independent declarative regions.
      let parent := ((← names).scopes[scope.index]!).parent.getD scope
      let alternative ← openRegion .generate parent
      dependencies := dependencies ++ (← indexRegion alternative library source child stack)
    | some .parameterList => addInterface scope source (.node .genericClause [child]) .parameter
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
  let kind ← match tree.kind? with
    | some .signalDecl => pure DeclKind.signal
    | some .constantDecl => pure .constant
    | some .variableDecl => pure (if View.hasToken "shared" tree then .sharedVariable else .variable)
    | some .fileDecl => pure .file
    | some .typeDecl => pure .type_
    | some .subtypeDecl => pure .subtype_
    | some .aliasDecl => pure .alias_
    | some .attributeDecl =>
      -- Attribute specifications reference an existing name; they do not declare it.
      if View.hasToken "of" tree then return [] else pure .attribute_
    | some .componentDecl => pure .component
    | some .subprogramDecl | some .subprogramBody =>
      pure (if View.hasToken "function" tree then .function_ else .procedure)
    | some .packageDecl | some .packageBody | some .packageInstantiation =>
      raise origin .unsupported "nested packages require package-completion analysis"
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

private def build (files : List SourceFile) : Build Unit := do
  let registry ← openRegion .library ⟨0⟩
  makePrelude registry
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

end UnitIndex

/-- Index declarations, regions, and dependencies without choosing a top or
instantiating any circuit. This does not yet type-check expression bodies. -/
def indexFiles (files : List SourceFile) : Result Units.Index := do
  let initial : UnitIndex.State := {index := {sources := files.toArray, names := {}}}
  let (_, state) ← (UnitIndex.build files).run initial
  state.index.validate
  return state.index

end LeanVHDL.ResolvedCore
