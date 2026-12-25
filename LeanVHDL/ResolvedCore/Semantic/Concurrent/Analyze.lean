/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Disconnection
import LeanVHDL.ResolvedCore.Semantic.Concurrent.Sensitivity

/-!
# Analyzing concurrent regions

The concurrent analyzer builds reusable templates for processes, assignments, blocks,
instantiations and generate statements. It resolves interface associations and configuration
rules using the declarations visible at each site.

The analyzer checks the alternatives of a generate statement before elaboration chooses
which ones to instantiate.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent
open VHDLFrontEnd

private abbrev Build := StateT Library (Except Diagnostics)
private def fail (origin : Origin) (code : ErrorCode) (message : String) : Build α := liftM (errorAt origin code message)
private def expr (point : Names.Point) (tree : CST.Tree) (expected : Option SubtypeId := none) : Build Expr := do
  let (value, library) ← Batch.analyzeExpression (← get) point tree expected
  set library
  return value

/-- Port names in the association itself are permitted to have linkage mode. -/
private def portName (point : Names.Point) (tree : CST.Tree) (expected : Option SubtypeId) : Build Expr := do
  let (value, library) ← Batch.analyzeLinkageActual (← get) point tree expected
  set library
  return value

private def object (id : DeclId) : Build Semantic.Object := do
  let .object value ← Behavior.binding (← get) id | fail {} .invalidCore "interface object has no binding"
  return value
private def declaration (id : DeclId) : Build Names.Declaration := do (← get).names.getDeclaration id
private def first (type : TypeId) : Build SubtypeId := do
  let some type := (← get).types[type.index]? | fail {} .invalidCore "missing type"
  return type.firstSubtype

def interface (library : Library) (scope : ScopeId) (kind : Names.DeclKind) : List DeclId :=
  ((library.names.scopes[scope.index]?).map (·.declarations) |>.getD []).filter fun id =>
    (library.names.declarations[id.index]?).any (·.kind == kind)

private def resolveName (point : Names.Point) (tree : CST.Tree) : Build DeclId := do
  let parts := tree.tokens.filterMap fun token => if token.text == "." then none else some (Names.Designator.ofToken token)
  let [id] ← (← get).names.resolveSelected point parts | fail (View.origin 0 tree) .ambiguous "selected name is not unique"
  return id

private def scopeOf (id : DeclId) : Build ScopeId := do
  let some scope := (← declaration id).memberScope | fail {} .invalidCore "declaration has no interface region"
  return scope

/-- Keep interface names separate from the caller's expressions in a port map. -/
private def formalName (point : Names.Point) (formals : List DeclId) (tree : CST.Tree) :
    Build (DeclId × Expr) := do
  let (value, library) ← Batch.analyzeFormalName (← get) point tree formals
  set library
  let some id := denotedObject value | fail value.origin .invalidPortMap "expected a formal name"
  return (id, value)

/-- Resolve the converter in the caller and the enclosed name in the child
interface. A plain indexed formal is a selection, even when the caller
has a signal of the same name. -/
private def conversionFormal? (point : Names.Point) (formals : List DeclId)
    (tree : CST.Tree) : Build (Option (DeclId × Expr × List DeclId)) := do
  let some applied := (tree.find .appliedName).head? | return none
  let some args := View.child? .associationList applied | return none
  let [argument] := View.children .association args | return none
  let [name] := View.children .expression argument | return none
  let some token := name.tokens.head? | return none
  let library ← get
  let some id := formals.find? (fun id => library.names.declarations[id.index]!.name.key ==
    (Names.Designator.ofToken token).key) | return none
  let head := CST.Tree.node .name (applied.children.filter (·.kind? != some .associationList))
  let .ok candidates := Batch.conversionCandidates library point head | return none
  let converters := candidates.filter fun candidate =>
    match library.bindings[candidate.index]?.join with
    | some (.callable _) | some (.subtype _) => true
    | _ => false
  if converters.isEmpty then return none
  let (_, selection) ← formalName point formals name
  return some (id, selection, converters)

/-- A whole formal excludes all other associations. Disjoint selections may
use different conversion functions. Elaboration checks the resulting leaves. -/
private def checkFormal (mapped : List Association) (id : DeclId) (selection : Expr)
    (origin : Origin) : Build Unit := do
  let whole (value : Expr) := value.term matches .reference _
  for previous in mapped.filter (·.formal == id) do
    if whole selection || whole previous.selection || previous.selection.term == selection.term then
      fail origin .invalidPortMap "duplicate or overlapping formal associations"
  if mapped.any (·.formal == id) && mapped.getLast?.any (·.formal != id) then
    fail origin .invalidPortMap "individual associations of a formal must be consecutive"

/-- Only an application covering the entire actual can be a converter.
In `not flags(i)` the applied name covers just the operand of the operator. -/
private def conversionSyntax (tree : CST.Tree) : Bool :=
  (tree.find .appliedName).head?.any (fun applied => applied.span? == tree.span?)

/-- Separate a unary conversion of a signal name from an ordinary expression.
An explicit INERTIAL always requests an anonymous signal (§6.5.7.1). -/
private def inputConversion? (library : Library) (expression : Expr) : Option (Expr × Expr) := do
  let inner := match expression.term with
    | .checkSubtype _ arg => arg
    | _ => expression
  let signal ← match inner.term with
    | .call (.declaration id) [arg] => do
      let .callable fn ← library.bindings[id.index]?.join | none
      let [_] := fn.parameters | none
      pure arg
    | .convert _ arg => pure arg
    | _ => none
  let some root := denotedObject signal | none
  let .object obj ← library.bindings[root.index]?.join | none
  guard (obj.parameterClass.getD obj.class_ == .signal)
  return (signal, inner)

/-- Require a static signal for a conversion. LINKAGE may name a port
of any mode but cannot be used to read or assign it. -/
private def checkPortSignal (library : Library) (mode : PortMode) (signal : Expr) : Build Unit := do
  let (.signal, _) ← Behavior.targetInfo library 1024 signal
    | fail signal.origin .invalidPortMap "port association requires a signal"
  unless Semantic.staticName 1024 signal do
    fail signal.origin .invalidPortMap "a converted port actual requires a static signal name"
  if ![.in_, .linkage].contains mode then Behavior.checkTarget library .signal signal

/-- A port conversion consumes a sampled value. A function requiring a
signal parameter needs a signal object, which a sample cannot supply. -/
private def checkInputConverter (library : Library) (expr : Expr) : Build Unit := do
  if let .call (.declaration id) _ := expr.term then
    let .callable fn ← Behavior.binding library id | fail expr.origin .invalidCore "missing converter"
    unless fn.parameters.all (·.class_ == .constant) do
      fail expr.origin .invalidPortMap "port conversion requires a constant parameter"

/-- Resolve an output conversion by both ends of the connection. When
both directions have the same type, either can carry the value directly. -/
private def portConversion (point : Names.Point) (candidates : List DeclId)
    (selection : Expr) (mode : PortMode) (tree : CST.Tree) (origin : Origin) :
    Build (Expr × PortConversion) := do
  let bidirectional := mode == .inout || mode == .linkage
  let expression ← if mode == .linkage then portName point tree selection.subtype
    else expr point tree (if bidirectional then selection.subtype else none)
  let library ← get
  let (signal, inward) ← if bidirectional then do
      let conversion := if conversionSyntax tree then inputConversion? library expression else none
      let (arg, inner) := conversion.getD (expression, expression)
      checkInputConverter library inner
      pure (arg, some inner)
    else pure (expression, none)
  checkPortSignal library mode signal
  let viable := candidates.filterMap fun id => outputConversion? library id selection signal.type
  let [outward] := viable
    | fail origin .invalidPortMap "expected one matching formal conversion"
  return (signal, {outward := some outward, inward})

/-- A missing association and an explicit OPEN both use the declared
default. Only a whole output may be left without a source expression. -/
private def defaultActual (obj : Semantic.Object) (kind : Names.DeclKind) (origin : Origin) :
    Build Actual := do
  if kind == .port && obj.mode != .in_ && !fullyConstrained (← get) obj.subtype then
    fail origin .invalidPortMap "unconstrained output or linkage port must be connected"
  if let some value := obj.initial then return .default_ value
  if kind == .generic_ || obj.mode == .in_ then
    fail origin .invalidPortMap "required generic/input is unassociated"
  return .open_

/-- Check the actual in the caller's scope. An explicit INERTIAL creates
an anonymous signal and therefore need not denote a static signal name. -/
private def directActual (point : Names.Point) (kind : Names.DeclKind) (obj : Semantic.Object)
    (selection : Expr) (actual : CST.Tree) (origin : Origin) : Build Actual := do
  let inertial := View.hasToken "inertial" actual
  if inertial && (kind != .port || obj.mode != .in_) then
    fail origin .invalidPortMap "inertial actual requires an input signal interface"
  if actual.tokens.getLast?.any (·.canonical == "open") then
    unless selection.term matches .reference _ do
      fail origin .invalidPortMap "individual associations cannot be open"
    return ← defaultActual obj kind origin
  let tree := if View.hasToken "=>" actual then (View.children .expression actual).getLast! else actual
  let value ← if obj.mode == .linkage then portName point tree selection.subtype
    else expr point tree selection.subtype
  if kind == .port && !inertial && !Semantic.staticName 1024 value then
    if let some root := denotedObject value then
      if let some (.object source) := (← get).bindings[root.index]?.join then
        if source.parameterClass.getD source.class_ == .signal then
          fail value.origin .invalidPortMap "a signal port actual requires a static name"
  return .expression value

/-- Preserve the formal and conversion candidates until the actual has
provided the result type for overload selection. -/
private def convertedAssociation? (point : Names.Point) (formals : List DeclId)
    (actual : CST.Tree) (origin : Origin) : Build (Option Association) := do
  let [formalTree, valueTree] := View.children .expression actual | return none
  let some (id, selection, candidates) ← conversionFormal? point formals formalTree | return none
  let port ← object id
  if port.mode == .in_ || View.hasToken "inertial" actual then
    fail origin .invalidPortMap "formal conversion requires an output port"
  let (value, conversion) ← portConversion point candidates selection port.mode valueTree origin
  return some {formal := id, selection, actual := .expression value, conversion, origin}

/-- A positional or omitted association refers to the entire object. -/
private def wholeName (id : DeclId) (origin : Origin) : Build Expr := do
  let obj ← object id
  let type := (← Behavior.subtype (← get) obj.subtype).base
  return {type, subtype := some obj.subtype, term := .reference id, origin}

/-- A conversion of a signal in an input association follows the signal
network without the extra delta of an implicit concurrent assignment. -/
private def directAssociation (point : Names.Point) (kind : Names.DeclKind) (id : DeclId)
    (selection : Expr) (actual : CST.Tree) (origin : Origin) : Build Association := do
  let obj ← object id
  let value ← directActual point kind obj selection actual origin
  let inertial := View.hasToken "inertial" actual
  if let (.port, .expression expression) := (kind, value) then
    let tree := (View.children .expression actual).getLast?.getD actual
    if [.in_, .inout, .linkage].contains obj.mode && !inertial && conversionSyntax tree then
      if let some (arg, inward) := inputConversion? (← get) expression then
        checkInputConverter (← get) inward
        checkPortSignal (← get) obj.mode arg
        if obj.mode != .in_ && arg.type != selection.type then
          fail arg.origin .invalidPortMap "direct outward path requires matching types"
        let outward := if obj.mode == .in_ then none else some selection
        return {formal := id, selection, actual := .expression arg, origin,
                conversion := some {outward, inward := some inward}}
    if obj.mode == .linkage then checkPortSignal (← get) obj.mode expression
    else if obj.mode != .in_ then Behavior.checkTarget (← get) .signal expression
  return {formal := id, selection, actual := value, origin, inertial,
          wasOpen := actual.tokens.getLast?.any (·.canonical == "open")}

/-- Resolve associations in source order. The elaborator checks scalar
coverage once the instance's generic-dependent bounds are known. -/
private def associations (point : Names.Point) (scope : ScopeId) (kind : Names.DeclKind)
    (mapTree : Option CST.Tree) (origin : Origin) (complete : Bool := true) : Build (List Association) := do
  let formals := interface (← get) scope kind
  let actuals := mapTree.bind (View.child? .associationList) |>.map (View.children .association) |>.getD []
  let mut mapped : List Association := []
  let mut named := false
  for actual in actuals do
    if (View.child? .subtypeIndication actual).isSome then
      fail origin .typeMismatch "subtype indication requires a generic type formal"
    let explicit := View.hasToken "=>" actual
    if named && !explicit then fail origin .invalidPortMap "positional association follows a named association"
    named := explicit
    if kind == .port && explicit then
      if let some entry ← convertedAssociation? point formals actual origin then
        checkFormal mapped entry.formal entry.selection origin
        mapped := mapped ++ [entry]
        continue
    let (id, selection) ← if explicit then do
      let some name := View.child? .expression actual | fail origin .invalidPortMap "missing formal designator"
      formalName point formals name
    else do
      let some id := formals[mapped.length]? | fail origin .invalidPortMap "too many associations"
      pure (id, ← wholeName id origin)
    checkFormal mapped id selection origin
    mapped := mapped ++ [← directAssociation point kind id selection actual origin]
  for id in formals do
    if complete && !mapped.any (·.formal == id) then
      let actual ← defaultActual (← object id) kind origin
      mapped := mapped ++ [{formal := id, selection := ← wholeName id origin, actual, wasOpen := true, origin}]
  return mapped

private def childRegion (library : Library) (parent : ScopeId) (tree : CST.Tree) : Result Units.Region := do
  let some region := library.index.regions.find? (fun region => region.tree == tree &&
    (library.names.scopes[region.scope.index]?).any (·.parent == some parent))
    | errorAt (View.origin 0 tree) .invalidCore "concurrent region was not indexed"
  return region

private def architecture (entity : DeclId) (name : Option Names.Designator) : Build (Option DeclId) := do
  if let some name := name then
    let library ← get
    let candidates := library.index.units.toList.filter (fun unit => unit.kind == .architecture && unit.primary == some entity &&
      (library.names.declarations[unit.declaration.index]?).any (·.name.key == name.key))
    let [unit] := candidates | fail (← declaration entity).origin .unresolvedName "architecture does not belong to the selected entity"
    return some unit.declaration
  return none

private def requirePreviouslyAnalyzed (point : Names.Point) (id : DeclId) (origin : Origin) : Build Unit := do
  let library ← get
  let some target := library.index.units.find? (·.declaration == id) | fail origin .invalidBinding "referenced library unit does not exist"
  let mut scope := some point.scope
  for _ in [:library.names.scopes.size+1] do
    let some current := scope | break
    if let some owner := library.index.units.find? (·.scope == current) then
      let earlier := target.origin.source < owner.origin.source || (target.origin.source == owner.origin.source &&
        (target.origin.span.map (·.stop)).getD 0 ≤ (owner.origin.span.map (·.start)).getD 0)
      if !earlier then fail origin .unresolvedName "entity/configuration must have been analyzed before its reference"
      return
    scope := (library.names.scopes[current.index]?).bind (·.parent)
  fail origin .invalidCore "library-unit reference has no owning design unit"

private def configurationRoot (id : DeclId) : Build (DeclId × DeclId) := do
  let library ← get
  let some unit := library.index.units.find? (fun unit => unit.declaration == id && unit.kind == .configuration) | fail {} .invalidBinding "configuration declaration does not exist"
  let entityName ← View.required unit.origin.source .name unit.tree
  let [token] := entityName.tokens | fail unit.origin .invalidBinding "configuration entity must be a simple name"
  let candidates ← library.names.selectMember unit.library (Names.Designator.ofToken token)
  let some entity := candidates.find? (fun id => (library.names.declarations[id.index]?).any (·.kind == .entity)) | fail unit.origin .invalidBinding "configuration entity does not exist in its library"
  let block ← View.required unit.origin.source .blockConfiguration unit.tree
  let list ← View.required unit.origin.source .instantiationList block
  let [name] := View.children .name list | fail unit.origin .invalidBinding "configuration requires an architecture block"
  let [token] := name.tokens | fail unit.origin .invalidBinding "root block specification must be an architecture name"
  let some architecture ← architecture entity (some (Names.Designator.ofToken token)) | fail unit.origin .invalidBinding "configuration architecture does not exist"
  requirePreviouslyAnalyzed (library.names.point unit.scope) entity unit.origin
  requirePreviouslyAnalyzed (library.names.point unit.scope) architecture unit.origin
  return (entity,architecture)

private def instanceTemplate (point : Names.Point) (source : Nat) (tree : CST.Tree) : Build InstanceTemplate := do
  let origin := View.origin source tree
  let name ← View.required source .name tree
  let applied := (name.find .appliedName).head?
  let head := applied.map (fun node => CST.Tree.node .name (node.children.filter (fun child => child.kind? != some .associationList))) |>.getD name
  let original ← resolveName point head
  let bindings := (← get).index.entityBindings.filter fun b => b.scope == point.scope && b.tree == tree
  let binding := bindings[0]?
  let id := binding.map (fun b => b.component.getD b.entity) |>.getD original
  let declaration ← declaration id
  if [.entity,.configuration].contains declaration.kind then requirePreviouslyAnalyzed point id origin
  let target ← if declaration.kind == .configuration && View.hasToken "configuration" tree then pure (Target.configuration id)
  else if declaration.kind == .entity && View.hasToken "entity" tree then do
    let architectureName ← if let some node := applied then
      let list ← View.required source .associationList node
      let [formal] := View.children .association list | fail origin .invalidBinding "entity aspect requires one architecture identifier"
      let [token] := formal.tokens | fail origin .invalidBinding "architecture must be a simple identifier"
      pure (some (Names.Designator.ofToken token))
      else pure none
    pure (Target.entity id (← architecture id architectureName))
  else if declaration.kind == .component then pure (.component original)
  else fail origin .invalidBinding "instantiated unit is not a component or an explicitly named entity"
  let interfaceId ← if declaration.kind == .configuration then pure (← configurationRoot id).1 else pure id
  let scope ← scopeOf interfaceId
  let mapping := (binding.map (·.objectMap)).orElse fun _ => View.child? .genericMap tree
  let generics ← associations point scope .generic_ mapping origin
  let ports ← associations point scope .port (View.child? .portMap tree) origin
  let mut specialized := none
  let mut configured := []
  for b in bindings do
    if let some component := b.component then
      let interfaceScope ← scopeOf b.entity
      let localPoint := (← get).names.point scope
      let generics ← b.entityMap.mapM fun map =>
        associations localPoint interfaceScope .generic_ (some map) origin
      let ports ← (b.indication.bind (View.child? .portMap)).mapM fun map =>
        associations localPoint interfaceScope .port (some map) origin
      let candidate : SpecializedBinding := {component, original := b.original, entity := b.entity, generics, ports}
      if let some site := b.configuredAt then configured := (site, candidate) :: configured
      if specialized.isNone then specialized := some candidate
  return {target, specialized, configured, generics, ports}

private def requireStatic (value : Expr) : Build Unit :=
  if value.staticness == .dynamic then fail value.origin .typeMismatch "generate expression must be globally static" else pure ()

private def choice (point : Names.Point) (source : Nat) (selector : Expr) (tree : CST.Tree) : Build Choice := do
  if View.hasToken "others" tree then return .others
  if tree.kind? == some .range then
    let (range, library) ← Batch.analyzeDiscreteRange (← get) point tree (some selector.type)
    set library
    if range.left.staticness != .local || range.right.staticness != .local then fail (View.origin source tree) .typeMismatch "case generate choices must be locally static"
    return .range range
  let value ← expr point tree (some (← first selector.type))
  if value.staticness != .local then fail value.origin .typeMismatch "case generate choices must be locally static"
  return .value value

private def alternativeName (tree : CST.Tree) : Option Names.Designator := do
  let tokens := tree.children.filterMap (fun | .token t => some t | _ => none)
  let (_,position) ← tokens.zipIdx.find? (fun (t,_) => t.text == ":")
  let token ← tokens[position-1]?
  return Names.Designator.ofToken token

private def checkAlternativeLabels (source : Nat) (trees : List CST.Tree) : Build Unit := do
  let mut names : List String := []
  for tree in trees do
    let name := alternativeName tree
    if let some name := name then
      if names.contains name.key then fail (View.origin source tree) .duplicate "duplicate generate alternative label"
      names := name.key :: names
    let tokens := View.directTokens tree
    for (token,position) in tokens.zipIdx do
      if token.canonical == "end" then
        if let some closing := tokens[position+1]? then
          if [.identifier,.extendedIdentifier].contains closing.kind then
            if !name.any (·.key == (Names.Designator.ofToken closing).key) then fail (View.origin source tree) .invalidBinding "generate body end label does not match its alternative label"

/-- Check each waveform and identify targets that require disconnection when GUARD is false.
Conditional and selected assignments share one destination across their alternatives. -/
private def checkTargets (library : Library) (guarded : Bool) :
    Nat → List Behavior.Statement → Result Bool
  | 0, _ => errorAt {} .invalidBinding "concurrent assignment exceeds statement-depth resource bound"
  | fuel+1, statements => do
    let mut disconnect := false
    for statement in statements do
      match statement.node with
      | .assignSignal target _ waveform =>
        let guards := (Behavior.destinations target).map fun part =>
          (denotedObject part).any fun id => (library.signalKind id).guarded
        if guards.contains true && guards.contains false then
          errorAt target.origin .typeMismatch "aggregate target mixes guarded and unguarded signals"
        if guards.contains true then
          unless guarded do
            errorAt statement.origin .invalidBinding "assignment to a guarded target requires guarded"
          disconnect := true
        if let .transactions elements := waveform then
          if elements.any (·.value.isNone) then errorAt statement.origin .invalidBinding "a concurrent waveform cannot contain a null transaction"
      | .branch _ yes no =>
        if ← checkTargets library guarded fuel (yes ++ no) then disconnect := true
      | .case_ _ _ alternatives =>
        if ← checkTargets library guarded fuel (alternatives.flatMap (·.statements)) then
          disconnect := true
      | _ => pure ()
    return disconnect

/-- Recheck the assignment rules on a stored concurrent template. -/
def validateConcurrentWaveforms (library : Library) (guarded : Bool) (fuel : Nat)
    (statements : List Behavior.Statement) : Result Unit :=
  discard (checkTargets library guarded fuel statements)

/-- Bind the block header and resolve its guard in the enclosing scope. -/
private def analyzeBlock (point : Names.Point) (source : Nat) (tree : CST.Tree) : Build Node := do
  let region ← childRegion (← get) point.scope tree
  let origin := View.origin source tree
  let mapping ← if Generics.requiresBinding tree then do
      pure (some (← Generics.objectMap source tree tree))
    else pure (View.child? .genericMap tree)
  let generics ← associations point region.scope .generic_ mapping origin
  let ports ← associations point region.scope .port (View.child? .portMap tree) origin
  let guard ← (View.child? .expression tree).mapM fun tree => do
    let library ← get
    let id ← library.names.lookupOne (library.names.point region.scope) (.identifier (.basic "guard"))
    -- The implicit declaration starts in the block declarative part.
    -- A GUARD in the condition therefore denotes an enclosing signal.
    let value ← Batch.analyzeCondition point tree
    pure (id,value)
  pure (.block_ region.scope generics ports guard)

/-- Recover the indexed parameter and check its static iteration bounds. -/
private def analyzeForGenerate (point : Names.Point) (tree : CST.Tree) (origin : Origin) : Build Node := do
  let region ← childRegion (← get) point.scope tree
  let library ← get
  let some parameter := (library.names.scopes[region.scope.index]!).declarations.find? (fun id => (library.names.declarations[id.index]?).any (·.kind == .loopParameter))
    | fail origin .invalidCore "generate parameter is missing"
  let object ← object parameter
  let .scalar range := (← Behavior.subtype (← get) object.subtype).constraint | fail origin .invalidCore "generate range is missing"
  requireStatic range.left
  requireStatic range.right
  pure (.forGenerate region.scope parameter range)

/-- Resolve each branch using its own indexed declarative region. -/
private def analyzeIfGenerate (point : Names.Point) (source : Nat) (tree : CST.Tree) : Build Node := do
  checkAlternativeLabels source (tree :: (View.nodes tree |>.filter (fun t => [.elsifBranch,.elseBranch].any (fun k => t.kind? == some k))))
  let region ← childRegion (← get) point.scope tree
  let condition ← Batch.analyzeCondition point (← View.required source .expression tree)
  requireStatic condition
  let mut alternatives := [GenerateAlternative.mk region.scope (some condition) []]
  for alternative in View.nodes tree |>.filter (fun child => [.elsifBranch,.elseBranch].any (fun k => child.kind? == some k)) do
    let region ← childRegion (← get) point.scope alternative
    let condition ← (View.child? .expression alternative).mapM (Batch.analyzeCondition point)
    if let some condition := condition then requireStatic condition
    alternatives := alternatives ++ [{scope := region.scope, condition}]
  pure (.ifGenerate alternatives)

/-- Check the static selector and all choices before selecting a branch. -/
private def analyzeCaseGenerate (point : Names.Point) (source : Nat) (tree : CST.Tree) : Build Node := do
  checkAlternativeLabels source (View.children .caseAlternative tree)
  let selector ← expr point (← View.required source .expression tree)
  requireStatic selector
  let mut alternatives := []
  for alternative in View.children .caseAlternative tree do
    let region ← childRegion (← get) point.scope alternative
    let choices ← (View.nodes alternative |>.filter (fun c => [.expression,.range,.choice].any (fun k => c.kind? == some k))).mapM (choice point source selector)
    alternatives := alternatives ++ [{scope := region.scope, choices}]
  pure (.caseGenerate selector alternatives)

/-- Resolve the visible Boolean signal that controls a guarded assignment. -/
private def guardSignal (point : Names.Point) (origin : Origin) : Build DeclId := do
  let id ← (← get).names.lookupOne point (.identifier (.basic "guard"))
  let obj ← object id
  if obj.class_ != .signal || (← Behavior.subtype (← get) obj.subtype).base != Builtin.boolean then
    fail origin .typeMismatch "guarded assignment requires a visible boolean GUARD signal"
  return id

/-- Lower concurrent behavior to an equivalent process. Ordinary guarded
assignments skip the entire waveform when false. Guarded signals retain
their control declaration so the compiler can schedule disconnections. -/
private def analyzeEquivalent (point : Names.Point) (source : Nat) (tree : CST.Tree)
    (origin : Origin) : Build Node := do
  if View.hasToken "force" tree || View.hasToken "release" tree then
    fail origin .typeMismatch "force/release are sequential statements"
  let guarded := View.hasToken "guarded" tree
  let guard ← if guarded then pure (some (← guardSignal point origin)) else pure none
  let tree := if guarded then
      CST.Tree.node (tree.kind?.getD .signalAssignment) (tree.children.filter fun
        | .token token => token.canonical != "guarded"
        | _ => true)
    else tree
  let (statement,library) ← Behavior.Batch.analyzeConcurrentStatement (← get) point source tree
  set library
  Behavior.validateConcurrentStatement library point.scope statement
  let disconnect ← checkTargets library guarded 1024 [statement]
  let postponed := View.hasToken "postponed" tree
  if let some id := guard.filter (fun _ => !disconnect) then
    let obj ← object id
    let condition : Expr := {
      origin, type := Builtin.boolean, subtype := some obj.subtype, term := .reference id }
    let gated : Behavior.Statement := {origin, node := .branch condition [statement] []}
    pure (.equivalent gated postponed none)
  else
    pure (.equivalent statement postponed guard)

/-- Disambiguate a bare component instantiation from a concurrent procedure call. -/
private def analyzeCallOrAssignment (point : Names.Point) (source : Nat) (tree : CST.Tree)
    (origin : Origin) (label : Option DeclId) : Build Node := do
  let component ← if tree.kind? == some .procedureCall then do
    let name ← View.required source .name tree
    let saved ← get
    let id ← try pure (some (← resolveName point name)) catch _ => set saved; pure none
    let library ← get
    pure (id.any (fun id => (library.names.declarations[id.index]?).any (·.kind == .component)))
    else pure false
  if component then
    if label.isNone then fail origin .invalidBinding "component instantiation requires a label"
    pure (.instance (← instanceTemplate point source tree))
  else
    analyzeEquivalent point source tree origin

/-- Check the optional label and dispatch by concurrent statement kind. -/
private def analyzeStatement (point : Names.Point) (source : Nat) (raw : CST.Tree) : Build Statement := do
  let origin := View.origin source raw
  let (label,tree) ← if raw.kind? == some .labelledStmt then do
    let library ← get
    let some site := library.index.declarations.find? (fun site => site.tree == raw &&
      (library.names.declarations[site.declaration.index]?).any (fun d => d.kind == .label && d.scope == point.scope))
      | fail origin .invalidCore "concurrent label was not indexed"
    let [tree] := View.nodes raw | fail origin .invalidCore "invalid labelled concurrent statement"
    pure (some site.declaration,tree)
  else pure (none,raw)
  let requiresLabel := [.instantiation,.blockStmt,.forGenerate,.ifGenerate,.caseGenerate].any (fun k => tree.kind? == some k)
  if requiresLabel && label.isNone then fail origin .invalidBinding "structural concurrent statement requires a label"
  if let some label := label then
    if requiresLabel || tree.kind? == some .processStmt then
      let .identifier name := (← declaration label).name | fail origin .invalidCore "invalid statement label"
      View.checkEndName source name tree
  let node ← match tree.kind? with
  | some .processStmt =>
    let region ← childRegion (← get) point.scope tree
    pure (Node.process_ region.scope)
  | some .instantiation => pure (.instance (← instanceTemplate point source tree))
  | some .blockStmt => analyzeBlock point source tree
  | some .forGenerate => analyzeForGenerate point tree origin
  | some .ifGenerate => analyzeIfGenerate point source tree
  | some .caseGenerate => analyzeCaseGenerate point source tree
  | some .signalAssignment | some .selectedAssignment | some .assertionStmt | some .procedureCall =>
    analyzeCallOrAssignment point source tree origin label
  | _ => fail origin .unsupported s!"unsupported concurrent statement {repr tree.kind?}"
  return {label, origin, node}

private def sourceFor (library : Library) (scope : ScopeId) : Result Nat := do
  let mut current := some scope
  for _ in [:library.names.scopes.size+1] do
    if let some scope := current then
      if let some unit := library.index.units.find? (·.scope == scope) then return unit.origin.source
      current := (library.names.scopes[scope.index]?).bind (·.parent)
  errorAt {} .invalidCore "concurrent region has no owning library unit"

private def bindingPoint (parent : Names.Point) (component : DeclId) : Build Names.Point := do
  let library ← get
  let (scope,names) ← library.names.openScope .block_ parent.scope
  let names := {names with scopes := names.scopes.modify scope.index (fun s => {s with parentLimit := some parent.before})}
  let source ← scopeOf component
  let mut names := names
  for kind in [Names.DeclKind.generic_,.port] do
    for id in interface library source kind do
      let d ← names.getDeclaration id
      names ← names.bindDirect scope d.name id
  modify fun library => {library with names}
  return names.point scope

private def defaultBindingEntity (component : DeclId) : Build (Option DeclId) := do
  let library ← get
  let d ← declaration component
  let candidates ← library.names.potentialCandidates (library.names.point d.scope) d.name
  if let some entity := candidates.find? (fun id => (library.names.declarations[id.index]?).any (·.kind == .entity)) then return some entity
  let mut scope := some d.scope
  for _ in [:library.names.scopes.size+1] do
    let some current := scope | break
    if let some owner := library.index.units.find? (·.scope == current) then
      return (library.index.units.find? (fun unit => unit.kind == .entity && unit.library == owner.library && (library.names.declarations[unit.declaration.index]!).name.key == d.name.key)).map (·.declaration)
    scope := (library.names.scopes[current.index]?).bind (·.parent)
  return none

private def bindingRule (point : Names.Point) (owner : ScopeId) (source : Nat) (tree : CST.Tree) (primaryRules : List BindingRule := []) : Build BindingRule := do
  let origin := View.origin source tree
  let componentName ← View.required source .name tree
  let component ← resolveName point componentName
  if (← declaration component).kind != .component then fail origin .invalidBinding "configuration item does not denote a component"
  let list ← View.required source .instantiationList tree
  let selection ← if View.hasToken "all" list then pure InstantiationSelection.all
    else if View.hasToken "others" list then pure .others
    else do
      let mut labels := []
      for name in View.children .name list do
        let [token] := name.tokens | fail origin .invalidBinding "instance selection requires simple labels"
        let library ← get
        let id ← library.names.lookupOne (library.names.point owner) (Names.Designator.ofToken token)
        if (← declaration id).kind != .label then fail origin .invalidBinding "configuration label is not an instantiation label"
        labels := labels ++ [id]
      pure (.labels labels)
  let indication := View.child? .bindingIndication tree
  let mut target := none
  let mut explicitOpen := false
  let mut generics := none
  let mut ports := none
  let mut incremental := false
  if let some indication := indication then
    if (View.directTokens indication).any (·.canonical == "open") then
      explicitOpen := true
      if (View.child? .genericMap indication).isSome || (View.child? .portMap indication).isSome then fail origin .invalidBinding "open entity aspect cannot have interface maps"
    else
      let interfaceId ← if View.hasToken "use" indication then do
        let name ← View.required source .name indication
        let applied := (name.find .appliedName).head?
        let head := applied.map (fun node => CST.Tree.node .name (node.children.filter (fun c => c.kind? != some .associationList))) |>.getD name
        let id ← resolveName point head
        requirePreviouslyAnalyzed point id origin
        let interfaceId ← if View.hasToken "configuration" indication then
          target := some (.configuration id)
          pure (← configurationRoot id).1
        else
          if (← declaration id).kind != .entity then fail origin .invalidBinding "binding entity aspect does not denote an entity"
          let architectureName ← applied.mapM fun applied => do
            let list ← View.required source .associationList applied
            let [token] := list.tokens.filter (fun t => t.text != "(" && t.text != ")") | fail origin .invalidBinding "binding architecture must be a simple name"
            pure (Names.Designator.ofToken token)
          target := some (.entity id (← architecture id architectureName))
          pure id
        pure interfaceId
      else do
        if tree.kind? == some .configurationSpec then fail origin .invalidBinding "incremental binding is only permitted in a component configuration"
        incremental := true
        let targets : List Target := (primaryRules.filter (fun r => r.scope == owner && r.component == component)).filterMap (·.target) |>.eraseDups
        let entity ← match targets with
          | [.entity entity _] => pure entity
          | [.configuration id] => pure (← configurationRoot id).1
          | [] =>
            let some entity ← defaultBindingEntity component | fail origin .invalidBinding "incremental binding has no primary entity"
            pure entity
          | _ => fail origin .invalidBinding "incremental binding selects incompatible primary entities"
        pure entity
      if tree.kind? == some .componentConfiguration && primaryRules.any (fun r => r.scope == owner && r.component == component && !r.explicitOpen) then incremental := true
      -- The actual types in a generic component can differ at each site.
      -- Its maps were checked above in the concrete instance template.
      unless (← get).index.entityBindings.any (fun b =>
          b.scope == owner && b.indication == some indication) do
        let actualPoint ← bindingPoint point component
        let interfaceScope ← scopeOf interfaceId
        generics ← (View.child? .genericMap indication).mapM (fun map =>
          associations actualPoint interfaceScope .generic_ (some map) origin (!incremental))
        ports ← (View.child? .portMap indication).mapM (fun map =>
          associations actualPoint interfaceScope .port (some map) origin (!incremental))
  if incremental && generics.isNone && ports.isNone then fail origin .invalidBinding "incremental binding requires a generic or port map"
  return {scope := owner,component,selection,target,explicitOpen,incremental,generics,ports,origin}

private def configurationPoint (parent : Names.Point) (owner : ScopeId) (source : Nat) (block : CST.Tree) : Build Names.Point := do
  let library ← get
  let (scope,names) ← library.names.openScope .block_ parent.scope
  let mut names := names
  -- The configured block's visible declarations extend into configuration items.
  let ownerPoint := library.names.point owner
  let mut seen : List String := []
  for d in library.names.declarations do
    if !seen.contains d.name.key then
      seen := d.name.key :: seen
      let ids ← library.names.lookup ownerPoint d.name
      for id in ids do names ← names.bindDirect scope d.name id
  for clause in View.children .useClause block do
    for name in View.children .name clause do
      let parts := name.tokens.filterMap (fun t => if t.text == "." then none else some (Names.Designator.ofToken t))
      let all := name.tokens.getLast?.any (·.canonical == "all")
      let ids ← names.resolveSelected (names.point scope) (if all then parts.dropLast else parts)
      for id in ids do
        if all then
          let d ← names.getDeclaration id
          unless [.package_, .library].contains d.kind do
            fail (View.origin source name) .invalidBinding "configuration use .all requires a library or package"
          let some members := d.memberScope | fail d.origin .invalidCore "package has no members"
          names ← names.use scope (.all members) (View.origin source name)
        else names ← names.use scope (.declaration id) (View.origin source name)
  modify fun library => {library with names}
  return names.point scope

private def configuredSelection (owner : ScopeId) (source : Nat) (tree : CST.Tree) : Build BlockSelection := do
  let origin := View.origin source tree
  let list ← View.required source .instantiationList tree
  let [name] := View.children .name list | fail origin .invalidBinding "block configuration requires one block specification"
  let applied := (name.find .appliedName).head?
  let head := applied.map (fun node => CST.Tree.node .name (node.children.filter (fun c => c.kind? != some .associationList))) |>.getD name
  let library ← get
  let label ← resolveName (library.names.point owner) head
  let d ← declaration label
  if d.scope != owner || d.kind != .label then fail origin .invalidBinding "configured block must be immediately within its enclosing block"
  let some child := d.memberScope | fail origin .invalidBinding "configured label does not denote a block or generate"
  let some region := library.index.regions.find? (·.scope == child) | fail origin .invalidCore "configured block has no source region"
  if region.tree.kind? == some .forGenerate then
    let some parameter := (library.names.scopes[child.index]!).declarations.find? (fun id => (library.names.declarations[id.index]?).any (·.kind == .loopParameter)) | fail origin .invalidCore "generate parameter is absent"
    let object ← object parameter
    let choice ← applied.mapM fun node => do
      let list ← View.required source .associationList node
      let [association] := View.children .association list | fail origin .invalidBinding "generate specification requires one value or range"
      if View.hasToken "=>" association then fail origin .invalidBinding "named association is not a generate specification"
      let [value] := View.nodes association | fail origin .invalidBinding "generate specification is not a value or range"
      let subtypeName ← match value.tokens with
        | [token] => do
          let ids ← library.names.lookup (library.names.point owner) (Names.Designator.ofToken token)
          pure (ids.any fun id => [.type_, .subtype_].contains library.names.declarations[id.index]!.kind)
        | _ => pure false
      if subtypeName || value.kind? == some .range || (rangeAttribute? value).isSome then
        let (range,library) ← Batch.analyzeDiscreteRange (← get) (library.names.point owner) value (some (library.subtypes[object.subtype.index]!).base)
        set library
        requireStatic range.left
        requireStatic range.right
        pure (Choice.range range)
      else
        let value ← expr (library.names.point owner) value (some object.subtype)
        requireStatic value
        pure (Choice.value value)
    return {scope := child,choice,origin}
  else if region.tree.kind? == some .ifGenerate || region.tree.kind? == some .caseGenerate then
    let alternatives := if region.tree.kind? == some .ifGenerate then region.tree :: (View.nodes region.tree |>.filter (fun t => [.elsifBranch,.elseBranch].any (fun k => t.kind? == some k))) else View.children .caseAlternative region.tree
    let selected ← if let some applied := applied then do
      let list ← View.required source .associationList applied
      let [token] := list.tokens.filter (fun t => t.text != "(" && t.text != ")") | fail origin .invalidBinding "conditional generate specification requires an alternative label"
      let some selected := alternatives.find? (fun t => (alternativeName t).any (·.key == (Names.Designator.ofToken token).key)) | fail origin .invalidBinding "unknown generate alternative label"
      pure selected
    else
      if region.tree.kind? == some .caseGenerate || (alternativeName region.tree).isSome then fail origin .invalidBinding "this generate configuration requires an alternative label"
      pure region.tree
    let region ← childRegion library owner selected
    return {scope := region.scope,origin}
  else
    if region.tree.kind? != some .blockStmt || applied.isSome then fail origin .invalidBinding "generate specification on a non-generate block"
    return {scope := child,origin}

private partial def configurationRules (point : Names.Point) (owner : ScopeId) (source : Nat) (block : CST.Tree)
    (primaryRules : List BindingRule) (ancestors : List (ScopeId × DeclId × InstantiationSelection) := []) (blocks : List BlockSelection := [])
    : Build (List BindingRule × List ConfiguredBlock) := do
  let point ← configurationPoint point owner source block
  let mut rules := []
  let mut configuredBlocks := []
  for item in View.nodes block do
    if item.kind? == some .componentConfiguration then
      let mut rule ← bindingRule point owner source item primaryRules
      if let some nested := View.child? .blockConfiguration item then
        let target ← match rule.target with
          | some (.entity entity architecture) => pure (entity,architecture)
          | some _ => fail rule.origin .invalidBinding "a configuration entity aspect cannot have a nested architecture configuration"
          | none =>
            if rule.explicitOpen then fail rule.origin .invalidBinding "open binding cannot have a nested architecture configuration"
            let some entity ← defaultBindingEntity rule.component | fail rule.origin .invalidBinding "nested default component configuration has no visible entity"
            pure (entity,none)
        let list ← View.required source .instantiationList nested
        let [name] := View.children .name list | fail rule.origin .invalidBinding "nested component block requires an architecture name"
        let [token] := name.tokens | fail rule.origin .invalidBinding "nested component block requires an architecture name"
        let some architecture ← architecture target.1 (some (Names.Designator.ofToken token)) | fail rule.origin .invalidBinding "nested architecture is absent"
        if target.2.any (· != architecture) then fail rule.origin .invalidBinding "nested block does not denote the bound architecture"
        rule := {rule with target := some (.entity target.1 (some architecture))}
        let library ← get
        let some unit := library.index.units.find? (·.declaration == architecture) | fail rule.origin .invalidCore "architecture unit is absent"
        let (nestedRules,nestedBlocks) ← configurationRules point unit.scope source nested primaryRules (ancestors ++ [(owner,rule.component,rule.selection)]) blocks
        rules := rules ++ nestedRules
        configuredBlocks := configuredBlocks ++ nestedBlocks
      rules := rules ++ [{rule with ancestors,blocks}]
    else if item.kind? == some .blockConfiguration then
      let selection ← configuredSelection owner source item
      let path := blocks ++ [selection]
      configuredBlocks := configuredBlocks ++ [{path,ancestors}]
      let (nestedRules,nestedBlocks) ← configurationRules point selection.scope source item primaryRules ancestors path
      rules := rules ++ nestedRules
      configuredBlocks := configuredBlocks ++ nestedBlocks
  return (rules,configuredBlocks)

/-- A design file is analyzed in source order. The index may arrange
separate input files by dependency, but cannot move a primary unit or a
package earlier within the same source. -/
private def checkUnitOrder (index : Units.Index) : Result Unit := do
  for unit in index.units do
    for dependency in unit.dependencies do
      let some target := index.units.find? (·.declaration == dependency) | continue
      if unit.origin.source != target.origin.source then continue
      if let (some owner, some prerequisite) := (unit.origin.span, target.origin.span) then
        if prerequisite.start > owner.start then
          errorAt unit.origin .unresolvedName "referenced library unit occurs later in this design file"

/-- A package declaration can be analyzed separately from its body. Once
the body is present, and for all local declarations, require a completion
in the correct region. The index links declarations by identity, so a
same-named subprogram in a nested block cannot serve as the body. -/
private def checkCompletions (library : Library) : Result Unit := do
  let index := library.index
  let mut completePackages := []
  for unit in index.units do
    if unit.kind != .packageBody then continue
    if index.isLogicBody unit.origin.source unit.primary ||
        index.isNumericBody unit.origin.source unit.primary ||
        index.isNumericBitBody unit.origin.source unit.primary ||
        index.isArithmeticBody unit.origin.source unit.primary then continue
    if let some primary := unit.primary then
      if let some region := (← library.names.getDeclaration primary).memberScope then
        completePackages := region :: completePackages
  for site in index.declarations do
    if site.tree.kind? != some .subprogramDecl then continue
    let d ← library.names.getDeclaration site.declaration
    unless [.function_, .procedure, .subprogramTemplate].contains d.kind do continue
    if index.completedTemplates.contains site.declaration then continue
    if library.names.scopes[d.scope.index]!.kind == .package_ &&
        !completePackages.contains d.scope then continue
    if library.mathRealScope == some d.scope && d.kind == .function_ then continue
    if library.foreignBodies.contains site.declaration then continue
    unless library.names.declarations.any (·.completionOf == some site.declaration) do
      errorAt d.origin .invalidBinding s!"missing body for '{d.name.spelling}' in its declarative region"

/-- All concurrent regions, including inactive generate alternatives, are checked. -/
def analyzeBehavior (behavior : Behavior.Program) : Result Program := do
  Behavior.validateProgram behavior
  for body in behavior.bodies do
    if body.owner matches .process_ _ .all then
      discard (allSensitivity behavior body.scope body.statements)
  checkUnitOrder behavior.library.index
  checkCompletions behavior.library
  let action : Build (Array Region) := do
    let mut regions := #[]
    for region in behavior.library.index.regions do
      if let some statements := View.child? .concurrentStatements region.tree then
        let source ← sourceFor (← get) region.scope
        let point := region.statementsAt.getD ((← get).names.point region.scope)
        let statements ← (View.nodes statements).mapM (analyzeStatement point source)
        if behavior.library.names.scopes[region.scope.index]!.kind == .entity then
          for statement in statements do
            match statement.node with
            | .process_ _ => pure () -- Checked with its sequential body.
            | .equivalent stmt _ _ =>
              match stmt.node with
              | .assert_ .. | .call .. => Behavior.checkPassive behavior [stmt]
              | _ => fail statement.origin .typeMismatch "illegal concurrent statement in an entity"
            | _ => fail statement.origin .typeMismatch "structural statement in an entity"
        regions := regions.push {scope := region.scope, statements}
    return regions
  let (regions,library) ← action.run behavior.library
  let configure : Build (List BindingRule × Array Configuration) := do
    let mut rules := []
    for site in library.index.configurationSites do
      rules := rules ++ [← bindingRule site.visibleAt site.scope site.source site.tree]
    let mut configurations := #[]
    for unit in library.index.units do
      if unit.kind == .configuration then
        let (entity,architecture) ← configurationRoot unit.declaration
        let library ← get
        let some root := library.index.units.find? (·.declaration == architecture) | fail unit.origin .invalidCore "configuration root architecture is absent"
        let block ← View.required unit.origin.source .blockConfiguration unit.tree
        let (configuredRules,blocks) ← configurationRules (library.names.point unit.scope) root.scope unit.origin.source block rules
        configurations := configurations.push {declaration := unit.declaration,entity,architecture,rules := configuredRules,blocks}
    return (rules,configurations)
  let ((bindingRules,configurations),library) ← configure.run library
  let (disconnections, library) ← analyzeDisconnections library
  validateLibrary library
  return {behavior := {behavior with library}, regions, bindingRules, configurations, disconnections}

/-- Analyze an entire design, optionally rejecting statically provable
runtime bounds failures, including those inside unexecuted statements. -/
def analyzeFilesWithBounds (files : List SourceFile) (strictBounds : Bool)
    (rootMap : Option Units.RootMap := none) : Result Program := do
  let library ← Semantic.analyzeIndex (← indexFiles files rootMap)
  analyzeBehavior (← Behavior.analyzeLibrary {library with strictBounds}).program

/-- Analyze with runtime bounds checks at their normal execution points. -/
def analyzeFiles (files : List SourceFile) : Result Program :=
  analyzeFilesWithBounds files false

end LeanVHDL.ResolvedCore.Semantic.Concurrent
