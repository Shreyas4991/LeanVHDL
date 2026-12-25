/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Resolve

/-!
# Elaborating a scalar hierarchy

The scalar elaborator builds the instances reachable from a selected entity and
architecture. It binds ports to actual signals, resolves local declarations and statements,
and allocates drivers for process assignments.

The general elaborator in `Semantic.Concurrent` handles designs that need generic
specialization, generate statements or composite objects.
-/

namespace LeanVHDL.ResolvedCore
open VHDLFrontEnd

private abbrev Build := StateT Design (Except Diagnostics)

private def raise (origin : Origin) (code : ErrorCode) (message : String) : Build α :=
  liftM (errorAt origin code message)

private def internSubtype (subtype : SubtypeDecl) : Build SubtypeId := do
  let table := (← get).subtypes
  if let some (_, index) := table.toList.zipIdx.find? (fun (entry, _) => entry == subtype) then
    return ⟨index⟩
  modify fun design => { design with subtypes := design.subtypes.push subtype }
  return ⟨table.size⟩

private def newObject (scope : Scope) (name : Identifier) (kind : ObjectKind)
    (subtype : SubtypeDecl) (origin : Origin) (initial : Option Value := none) : Build (ObjectId × Scope) := do
  if (lookupObject? (← get) scope name.key).isSome then
    raise origin .duplicate s!"duplicate object '{name.spelling}'"
  let subtypeId ← internSubtype subtype
  let id : ObjectId := ⟨(← get).objects.size⟩
  modify fun design => { design with
    objects := design.objects.push { name, kind, subtype := subtypeId, owner := scope.owner, initial, origin }
    instances := design.instances.modify scope.owner.index fun owner =>
      { owner with objects := owner.objects ++ [id] } }
  return (id, { scope with objects := id :: scope.objects })

private def initialValue (scope : Scope) (subtype : SubtypeDecl) (tree : CST.Tree) : Build Value := do
  let design ← get
  let expression ← resolveExpr design scope tree (some subtype.base)
  let some value := staticValue? design expression
    | raise expression.origin .unsupported "initial/default expressions must be locally static in the supported subset"
  if !valueInSubtype design.types subtype value then
    raise expression.origin .typeMismatch "initial value violates its subtype constraint"
  return value

private def declareObject (scope : Scope) (tree : CST.Tree) (initializerScope : Option Scope := none) : Build Scope := do
  let kind ← if tree.kind? == some .signalDecl then pure ObjectKind.signal
    else if tree.kind? == some .constantDecl then pure .constant
    else if tree.kind? == some .variableDecl then pure .variable
    else raise (View.origin scope.source tree) .unsupported "unsupported object declaration"
  if View.hasToken "shared" tree || View.hasToken "bus" tree || View.hasToken "register" tree then
    raise (View.origin scope.source tree) .unsupported "shared/guarded object declarations are not implemented"
  let subtype ← resolveSubtype scope.source scope.visibility (← View.required scope.source .subtypeIndication tree)
  let initial ← (View.child? .expression tree).mapM (initialValue (initializerScope.getD scope) subtype)
  if kind == .constant && initial.isNone then
    raise (View.origin scope.source tree) .unsupported "deferred constants are not implemented"
  let names ← View.required scope.source .identifierList tree
  let mut scope := scope
  for name in View.identifiers names do
    let (_, next) ← newObject scope name kind subtype (View.origin scope.source tree) initial
    scope := next
  return scope

private def driverFor (process : ProcessId) (target : ObjectId) (origin : Origin) : Build DriverId := do
  let drivers := (← get).drivers
  if let some (_, index) := drivers.toList.zipIdx.find? (fun (d, _) => d.owner == process && d.target == target) then
    return ⟨index⟩
  modify fun design => { design with drivers := design.drivers.push { target, owner := process, origin } }
  return ⟨drivers.size⟩

private def newProcess (scope : Scope) (name : String) (origin : Origin) : Build ProcessId := do
  let id : ProcessId := ⟨(← get).processes.size⟩
  modify fun design => { design with
    processes := design.processes.push { name, owner := scope.owner, sensitivity := [], body := [], origin }
    instances := design.instances.modify scope.owner.index fun owner =>
      { owner with processes := owner.processes ++ [id] } }
  return id

partial def exprReads (expression : Expr) : List ObjectId :=
  match expression.term with
  | .read id | .attribute id _ => [id]
  | .call _ args => args.flatMap exprReads
  | .index id index => id :: exprReads index
  | .literal _ => []

partial def stmtReads : Stmt → List ObjectId
  | .schedule _ waveform mechanism =>
    waveform.flatMap (fun element => exprReads element.value ++ exprReads element.after) ++
      match mechanism with | .transport => [] | .inertial reject => reject.toList.flatMap exprReads
  | .variableWrite _ value => exprReads value
  | .branch condition yes no => exprReads condition ++ yes.flatMap stmtReads ++ no.flatMap stmtReads
  | .null_ => []

private def inferredSensitivity (design : Design) (body : List Stmt) : List ObjectId :=
  (body.flatMap stmtReads).filter (fun id => (design.objects[id.index]?).any isSignal) |>.eraseDups

private def compileWaveform (scope : Scope) (type : TypeId) (tree : CST.Tree) : Build (List WaveformElement) := do
  let elements := View.children .waveformElement tree
  if elements.isEmpty then raise (View.origin scope.source tree) .unsupported "unaffected waveforms are not implemented"
  let mut result := []
  let mut previous : Option Int := none
  for element in elements do
    let expressions := View.children .expression element
    let valueTree :: tail := expressions
      | raise (View.origin scope.source element) .unsupported "expected waveform value"
    let value ← resolveExpr (← get) scope valueTree (some type)
    let after ← match tail with
      | [] => pure { type := Standard.time, term := .literal (.time 0), origin := View.origin scope.source element }
      | [delay] => resolveExpr (← get) scope delay (some Standard.time)
      | _ => raise (View.origin scope.source element) .unsupported "malformed waveform element"
    if let some (.time delay) := staticValue? (← get) after then
      if delay < 0 then raise after.origin .invalidLiteral "waveform delay must be nonnegative"
      if previous.any (· ≥ delay) then raise after.origin .invalidLiteral "waveform delays must be strictly increasing"
      previous := some delay
    else previous := none
    result := result ++ [WaveformElement.mk value after]
  return result

private def compileDelay (scope : Scope) (tree : CST.Tree) : Build DelayMechanism := do
  if View.hasToken "transport" tree then return .transport
  let reject ← (View.child? .expression tree).mapM (fun expr => do resolveExpr (← get) scope expr (some Standard.time))
  if let some expression := reject then
    if let some (.time value) := staticValue? (← get) expression then
      if value < 0 then raise expression.origin .invalidLiteral "inertial rejection time must be nonnegative"
  return .inertial reject

mutual

private partial def compileSequential (scope : Scope) (process : ProcessId) (tree : CST.Tree) : Build (List Stmt) := do
  let mut result := []
  for statement in View.nodes tree do
    result := result ++ (← compileStatement scope process statement)
  return result

private partial def compileStatement (scope : Scope) (process : ProcessId) (tree : CST.Tree) : Build (List Stmt) := do
  let origin := View.origin scope.source tree
  if tree.kind? == some .signalAssignment then
    if ["force", "release", "guarded"].any (fun token => View.hasToken token tree) then
      raise origin .unsupported "force/release/guarded assignments are not implemented"
    let targetTree ← View.required scope.source .name tree
    let target ← resolveExpr (← get) scope targetTree
    let .read id := target.term | raise origin .typeMismatch "assignment target must be a scalar signal"
    if !(← get).objects[id.index]?.any writableSignal then
      raise origin .typeMismatch "assignment target is not a writable signal"
    let driver ← driverFor process id origin
    let delayTree ← View.required scope.source .delayMechanism tree
    let mechanism ← compileDelay scope delayTree
    let waveforms ← (View.children .waveform tree).mapM (compileWaveform scope target.type)
    if waveforms.isEmpty then raise origin .unsupported "expected a waveform"
    for waveform in waveforms do
      if let .inertial (some rejection) := mechanism then
        if let some (.time reject) := staticValue? (← get) rejection then
          if let some first := waveform.head? then
            if let some (.time delay) := staticValue? (← get) first.after then
              if reject > delay then raise rejection.origin .invalidLiteral "rejection time exceeds the first waveform delay"
    let conditions ← (View.children .expression tree).mapM (fun expr => do resolveExpr (← get) scope expr (some Standard.boolean))
    if conditions.isEmpty then
      let [waveform] := waveforms | raise origin .unsupported "malformed signal assignment"
      return [.schedule driver waveform mechanism]
    if waveforms.length != conditions.length && waveforms.length != conditions.length + 1 then
      raise origin .unsupported "malformed conditional assignment"
    let mut tail := if waveforms.length == conditions.length + 1 then
      [Stmt.schedule driver waveforms.getLast! mechanism] else []
    for (condition, waveform) in (conditions.zip waveforms).reverse do
      tail := [.branch condition [.schedule driver waveform mechanism] tail]
    return tail
  else if tree.kind? == some .ifStmt then
    let condition ← resolveExpr (← get) scope (← View.required scope.source .expression tree) (some Standard.boolean)
    let yes ← compileSequential scope process (← View.required scope.source .sequentialStatements tree)
    let mut no := []
    if let some branch := View.child? .elseBranch tree then
      no ← compileSequential scope process (← View.required scope.source .sequentialStatements branch)
    for branch in (View.children .elsifBranch tree).reverse do
      let condition ← resolveExpr (← get) scope (← View.required scope.source .expression branch) (some Standard.boolean)
      let body ← compileSequential scope process (← View.required scope.source .sequentialStatements branch)
      no := [.branch condition body no]
    return [.branch condition yes no]
  else if tree.kind? == some .variableAssignment then
    if View.hasToken "when" tree then raise origin .unsupported "conditional variable assignments are not implemented"
    let target ← resolveExpr (← get) scope (← View.required scope.source .name tree)
    let .read id := target.term | raise origin .typeMismatch "expected a variable target"
    if (← get).objects[id.index]!.kind != .variable then raise origin .typeMismatch "target is not a variable"
    let value ← resolveExpr (← get) scope (← View.required scope.source .expression tree) (some target.type)
    return [.variableWrite id value]
  else if tree.kind? == some .nullStmt then return [.null_]
  else raise origin .unsupported s!"unsupported sequential statement {repr tree.kind?}"

end

private def componentInterfacesMatch (component entity : List PortSpec) : Bool :=
  component.length == entity.length && (component.zip entity).all fun (a, b) =>
    a.name.key == b.name.key && a.mode == b.mode && a.subtype.base == b.subtype.base &&
      a.subtype.constraint == b.subtype.constraint && a.subtype.resolution == b.subtype.resolution

private def chooseArchitecture (analysis : Analysis) (entity : EntityUnit)
    (selected : Option String) (origin : Origin) : Result ArchitectureUnit := do
  let candidates := analysis.architectures.toList.filter fun arch =>
    arch.entity.key == entity.name.key && arch.library == entity.library &&
      (selected.isNone || selected == some arch.name.key)
  match candidates with
  | [architecture] => return architecture
  | [] => errorAt origin .invalidBinding s!"no matching architecture for '{entity.name.spelling}'"
  | _ => errorAt origin .ambiguous s!"multiple architectures for '{entity.name.spelling}'; select one explicitly"

private def bindPorts (parent childScope : Scope) (specs : List PortSpec)
    (child : InstanceId) (map : Option CST.Tree) : Build Unit := do
  let mut associations : List (String × Option CST.Tree) := []
  if let some map := map then
    let list ← View.required parent.source .associationList map
    let mut position := 0
    let mut named := false
    for association in View.children .association list do
      let expressions := View.children .expression association
      let (formal, actual) ← if View.hasToken "=>" association then do
        named := true
        let head :: tail := expressions
          | raise (View.origin parent.source association) .invalidPortMap "missing formal port name"
        let key := View.text head
        if !specs.any (fun spec => spec.name.key == key) then
          raise (View.origin parent.source head) .invalidPortMap s!"unknown formal port '{key}'"
        match tail with
        | [actual] => pure (key, some actual)
        | [] =>
          if !association.tokens.any (fun token => token.canonical == "open") then
            raise (View.origin parent.source association) .invalidPortMap "missing port actual"
          pure (key, none)
        | _ => raise (View.origin parent.source association) .invalidPortMap "invalid named association"
      else do
        if named then raise (View.origin parent.source association) .invalidPortMap "positional actual follows a named association"
        let some spec := specs[position]?
          | raise (View.origin parent.source association) .invalidPortMap "too many positional actuals"
        position := position + 1
        let actual ← match expressions with
          | [actual] => pure (some actual)
          | [] => pure none
          | _ => raise (View.origin parent.source association) .invalidPortMap "invalid positional association"
        pure (spec.name.key, actual)
      if associations.any (fun (key, _) => key == formal) then
        raise (View.origin parent.source association) .invalidPortMap s!"port '{formal}' is associated more than once"
      associations := associations ++ [(formal, actual)]
  let ports := (← get).instances[child.index]!.ports
  let mut bindings := []
  for (spec, formal) in specs.zip ports do
    let actualTree := (associations.find? (fun (key, _) => key == spec.name.key)).bind Prod.snd
    let actual ← if let some actualTree := actualTree then do
      let expression ← resolveExpr (← get) parent actualTree (some spec.subtype.base)
      if spec.mode != .in_ then
        let .read id := expression.term
          | raise expression.origin .invalidPortMap "output/inout actual must denote a signal"
        if !(← get).objects[id.index]?.any writableSignal then
          raise expression.origin .invalidPortMap "output/inout actual is not a writable signal"
      if let some value := staticValue? (← get) expression then
        if !valueInSubtype (← get).types spec.subtype value then
          raise expression.origin .typeMismatch "port actual violates the formal subtype"
      if let .read id := expression.term then
        if (← get).objects[id.index]?.any isSignal then
          modify fun design => { design with objects := design.objects.modify formal.index fun object =>
            { object with aliasOf := some id } }
      pure (Actual.expression expression)
    else if spec.mode == .in_ then do
      let some initial := spec.initial
        | raise spec.origin .invalidPortMap s!"input port '{spec.name.spelling}' needs an actual or default"
      let expression ← resolveExpr (← get) childScope initial (some spec.subtype.base)
      let some value := staticValue? (← get) expression
        | raise spec.origin .unsupported "input defaults must be locally static"
      pure (Actual.expression { type := spec.subtype.base, term := .literal value, origin := spec.origin })
    else pure Actual.open_
    bindings := bindings ++ [PortBinding.mk formal actual]
  modify fun design => { design with instances := design.instances.modify child.index fun inst =>
    { inst with bindings } }

mutual

private partial def elaborateInstance (analysis : Analysis) (entity : EntityUnit) (selected : Option String)
    (label : String) (parent : Option InstanceId) (stack : List String)
    (bind : Option (Scope × Option CST.Tree) := none) : Build InstanceId := do
  let architecture ← chooseArchitecture analysis entity selected entity.origin
  let unitKey := entity.library ++ "." ++ entity.name.key ++ "." ++ architecture.name.key
  if stack.contains unitKey then raise entity.origin .recursiveHierarchy s!"recursive instantiation of '{unitKey}'"
  try
    let id : InstanceId := ⟨(← get).instances.size⟩
    modify fun design => { design with instances := design.instances.push {
      label, library := entity.library, entity := entity.name, architecture := architecture.name,
      parent, origin := architecture.origin } }
    let mut scope : Scope := {
      source := entity.origin.source, owner := id,
      visibility := entity.context.merge architecture.context }
    let mut ports := []
    for port in entity.ports do
      let initial ← port.initial.mapM (initialValue scope port.subtype)
      let (object, next) ← newObject scope port.name (.port port.mode) port.subtype port.origin initial
      scope := next
      ports := ports ++ [object]
    modify fun design => { design with instances := design.instances.modify id.index fun inst =>
      { inst with ports } }
    if let some (parentScope, map) := bind then bindPorts parentScope scope entity.ports id map
    scope := { scope with source := architecture.origin.source }
    let mut components : List (String × List PortSpec) := []
    for declaration in View.nodes architecture.tree do
      match declaration.kind? with
      | some .name | some .concurrentStatements => pure ()
      | some .signalDecl | some .constantDecl => scope ← declareObject scope declaration
      | some .componentDecl =>
        let name ← View.firstIdentifier scope.source declaration
        View.checkEndName scope.source name declaration
        if components.any (fun (key, _) => key == name.key) then
          raise (View.origin scope.source declaration) .duplicate s!"duplicate component '{name.spelling}'"
        let componentPorts ← readPorts scope.source scope.visibility declaration
        if componentPorts.any (fun port => port.initial.isSome) then
          raise (View.origin scope.source declaration) .unsupported "component port defaults are not implemented; use direct entity instantiation"
        components := components ++ [(name.key, componentPorts)]
      | some .useClause =>
        let visibility ← resolveContext scope.source (.node .contextClause [declaration]) scope.visibility
        scope := { scope with visibility }
      | _ => raise (View.origin scope.source declaration) .unsupported s!"unsupported architecture declaration {repr declaration.kind?}"
    let statements ← View.required scope.source .concurrentStatements architecture.tree
    if View.hasToken "postponed" statements then
      raise (View.origin scope.source statements) .unsupported "postponed concurrent statements are not implemented"
    let mut labels : List String := []
    for (statement, index) in (View.nodes statements).zipIdx do
      let (localLabel, body) ← if statement.kind? == some .labelledStmt then do
        if View.hasToken "postponed" statement then
          raise (View.origin scope.source statement) .unsupported "postponed concurrent statements are not implemented"
        let name ← View.firstIdentifier scope.source statement
        let [body] := View.nodes statement
          | raise (View.origin scope.source statement) .unsupported "invalid labelled statement"
        if labels.contains name.key then
          raise (View.origin scope.source statement) .duplicate s!"duplicate concurrent label '{name.spelling}'"
        labels := labels ++ [name.key]
        if body.kind? == some .processStmt then View.checkEndName scope.source name body
        pure (name.spelling, body)
      else pure (s!"$statement{index}", statement)
      if body.kind? == some .instantiation then
        let child ← elaborateInstantiation analysis scope components body (label ++ "." ++ localLabel) (unitKey :: stack)
        modify fun design => { design with instances := design.instances.modify id.index fun inst =>
          { inst with children := inst.children ++ [child] } }
      else if body.kind? == some .processStmt || body.kind? == some .signalAssignment then
        compileProcess scope (label ++ "." ++ localLabel) body
      else raise (View.origin scope.source body) .unsupported s!"unsupported concurrent statement {repr body.kind?}"
    return id
  catch errors =>
    throw (errors.map fun error => if error.path.isEmpty then { error with path := label } else error)

private partial def elaborateInstantiation (analysis : Analysis) (scope : Scope)
    (components : List (String × List PortSpec)) (tree : CST.Tree)
    (label : String) (stack : List String) : Build InstanceId := do
  let origin := View.origin scope.source tree
  if (View.child? .genericMap tree).isSome then raise origin .unsupported "generic maps are not implemented"
  let name ← View.required scope.source .name tree
  let tokens := name.tokens
  let direct := View.hasToken "entity" tree
  if View.hasToken "configuration" tree then raise origin .unsupported "configuration instantiations are not implemented"
  let (key, selected) ← if direct then do
    let head := tokens.takeWhile (fun token => token.text != "(")
    let names := head.filter (fun t => t.kind == .identifier || t.kind == .extendedIdentifier)
    let entity ← match names with
      | [entity] => pure entity
      | [library, entity] =>
        if library.canonical != "work" then raise origin .unknownLibrary "only work entity instantiations are implemented"
        pure entity
      | _ => raise origin .invalidBinding "invalid direct entity name"
    let selected ← if tokens.any (fun t => t.text == "(") then
      let suffix := tokens.dropWhile (fun t => t.text != "(")
      match suffix with
      | [_open, architecture, _close] => pure (some (Identifier.ofToken architecture).key)
      | _ => raise origin .invalidBinding "invalid architecture selector"
    else pure none
    pure ((Identifier.ofToken entity).key, selected)
  else
    let key := View.text name
    if !(components.any (fun (component, _) => component == key)) then
      raise origin .unresolvedName s!"unknown component '{key}'"
    pure (key, none)
  let some entity := analysis.entities.find? (fun entity => entity.name.key == key)
    | raise origin .invalidBinding s!"no entity binds component '{key}'"
  if !direct then
    let some (_, ports) := components.find? (fun (component, _) => component == key)
      | raise origin .invalidBinding "missing component declaration"
    if !componentInterfacesMatch ports entity.ports then
      raise origin .invalidBinding s!"component/entity interface mismatch for '{key}'"
  elaborateInstance analysis entity selected label (some scope.owner) stack (some (scope, View.child? .portMap tree))

private partial def compileProcess (scope : Scope) (label : String) (tree : CST.Tree) : Build Unit := do
  let origin := View.origin scope.source tree
  let process ← newProcess scope label origin
  let concurrent := tree.kind? == some .signalAssignment
  let mut localScope := scope
  let mut locals := []
  if !concurrent then
    if View.hasToken "postponed" tree then raise origin .unsupported "postponed processes are not implemented"
    -- The process-local declarations form a nested scope and may shadow outer objects.
    let mut declared : List String := []
    for declaration in View.nodes tree do
      if declaration.kind? == some .sensitivityList || declaration.kind? == some .sequentialStatements then continue
      if declaration.kind? != some .variableDecl && declaration.kind? != some .constantDecl then
        raise (View.origin scope.source declaration) .unsupported "unsupported process declaration"
      let names ← View.required scope.source .identifierList declaration
      for name in View.identifiers names do
        if declared.contains name.key then raise (View.origin scope.source names) .duplicate "duplicate process-local declaration"
        declared := declared ++ [name.key]
      let outerObjects := localScope.objects
      let scopeForDeclaration := { localScope with objects := locals }
      -- The new group hides its outer homographs even inside its initializer.
      let design ← get
      let hidden := (View.identifiers names).map (·.key)
      let visible := outerObjects.filter fun id =>
        !(design.objects[id.index]?).any (fun obj => hidden.contains obj.name.key)
      let next ← declareObject scopeForDeclaration declaration (some {localScope with objects := visible})
      locals := next.objects
      localScope := { localScope with objects := locals ++ outerObjects.filter (fun id => !locals.contains id) }
  let body ← if concurrent then compileStatement localScope process tree
    else compileSequential localScope process (← View.required scope.source .sequentialStatements tree)
  let inferred := inferredSensitivity (← get) body
  let mut sensitivity := if concurrent then inferred else []
  if let some list := View.child? .sensitivityList tree then
    if View.hasToken "all" list then sensitivity := inferred
    else
      for name in View.children .name list do
        let expression ← resolveExpr (← get) localScope name
        let .read id := expression.term | raise expression.origin .typeMismatch "sensitivity item must be a signal"
        if !(← get).objects[id.index]?.any isSignal then raise expression.origin .typeMismatch "sensitivity item must be a signal"
        sensitivity := (sensitivity ++ [id]).eraseDups
  modify fun design => { design with processes := design.processes.modify process.index fun value =>
    { value with body, sensitivity, locals, concurrentAssignment := concurrent } }

end

/-- Instantiate an already collected/analyzed scalar library without re-reading source units. -/
def elaborateAnalysisUnchecked (analysis : Analysis) (top : TopLevel) : Result Design := do
  if top.library.toLower != "work" then errorAt {} .unknownLibrary "only the working library is implemented"
  let key := if top.entity.startsWith "\\" then top.entity else top.entity.toLower
  let some entity := analysis.entities.find? (fun entity => entity.name.key == key)
    | errorAt {} .unresolvedName s!"unknown top-level entity '{top.entity}'"
  let initial : Design := {
    sources := analysis.sources, types := Standard.types, subtypes := Standard.subtypes,
    subprograms := Standard.subprograms, packages := Standard.packages, objects := #[],
    instances := #[], processes := #[], drivers := #[], root := ⟨0⟩ }
  let selected := top.architecture.map fun name => if name.startsWith "\\" then name else name.toLower
  let (root, design) ← (elaborateInstance analysis entity selected entity.name.spelling none []).run initial
  return { design with root }

/-- Compatibility entry point combining scalar analysis and elaboration. -/
def elaborateUnchecked (files : List SourceFile) (top : TopLevel) : Result Design := do
  elaborateAnalysisUnchecked (← analyze files) top

end LeanVHDL.ResolvedCore
