/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Analyze
import LeanVHDL.ResolvedCore.Semantic.Concurrent.Drivers
import LeanVHDL.ResolvedCore.Semantic.Concurrent.Sensitivity

/-!
# Concurrent program and hierarchy validation

The concurrent validator checks both source templates and elaborated hierarchies. It checks
region coverage, instance ownership, specialized types, port connections and process
sensitivities, and compares the stored drivers with those implied by the process bodies.

`checkDesign` returns a `CheckedDesign` carrying evidence that the structural checks
succeeded.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

private def require (ok : Bool) (message : String) (origin : Origin := {}) : Result Unit :=
  if ok then .ok () else errorAt origin .invalidCore message
private def scope (library : Library) (id : ScopeId) : Result Names.Scope :=
  match library.names.scopes[id.index]? with
  | some scope => .ok scope | none => errorAt {} .invalidCore "invalid concurrent scope"

/-- The checked converter consumes exactly the name selected by this
association. A converter in the opposite direction cannot stand in for it. -/
private def validateConversion (library : Library) (conversion : PortConversion)
    (mode : PortMode) (formal actual : Expr) (origin : Origin) : Result Unit := do
  require (conversion.outward.isSome == (mode != .in_) &&
    conversion.inward.isSome == [.in_, .inout, .linkage].contains mode)
    "wrong conversion direction for port mode" origin
  for (expr, source, target) in [(conversion.outward, formal, actual),
      (conversion.inward, actual, formal)] do
    let some expr := expr | continue
    validateExpression library 1024 expr
    if expr == source && [.inout, .linkage].contains mode then
      require (source.type == target.type) "direct path between different port types" origin
      continue
    let input ← match expr.term with
      | .call _ [arg] | .convert _ arg => pure arg
      | _ => errorAt origin .invalidCore "expected a unary port conversion"
    require (input == source && expr.type == target.type) "invalid port conversion endpoints" origin

private def validateAssociations (library : Library) (scope : ScopeId) (kind : Names.DeclKind) (associations : List Association) (complete : Bool := true) : Result Unit := do
  let formals := interface library scope kind
  for formal in formals do if complete then require (associations.any (·.formal == formal)) "incomplete interface map"
  for association in associations do
    require (formals.contains association.formal && denotedObject association.selection == some association.formal) "association formal belongs to a different interface" association.origin
    if association.inertial then
      let .object object ← Behavior.binding library association.formal | errorAt association.origin .invalidCore "formal is not an object"
      require (kind == .port && object.mode == .in_) "inertial actual on a non-input interface" association.origin
    validateExpression library 1024 association.selection
    match association.actual with
    | .expression value | .default_ value =>
      validateExpression library 1024 value
      if let some conversion := association.conversion then
        let .object obj ← Behavior.binding library association.formal
          | errorAt association.origin .invalidCore "expected a port"
        require (kind == .port) "conversion on a non-port" association.origin
        validateConversion library conversion obj.mode association.selection value association.origin
      else
        require (value.type == association.selection.type) "association nominal type mismatch" association.origin
      if kind == .port then
        let .object object ← Behavior.binding library association.formal | errorAt association.origin .invalidCore "formal is not an object"
        if object.mode == .linkage then
          if let .expression _ := association.actual then
            let (cls, _) ← Behavior.targetInfo library 1024 value
            require (cls == .signal && staticName 1024 value) "invalid linkage port actual" association.origin
        else if object.mode != .in_ then
          if let .expression _ := association.actual then Behavior.checkTarget library .signal value
    | .open_ =>
      let .object object ← Behavior.binding library association.formal | errorAt association.origin .invalidCore "formal is not an object"
      require (kind == .port && object.mode != .in_) "open required input or generic" association.origin

private def validateRule (program : Program) (rule : BindingRule) : Result Unit := do
  let library := program.behavior.library
  let _ ← scope library rule.scope
  let component ← library.names.getDeclaration rule.component
  require (component.kind == .component) "binding rule does not denote a component" rule.origin
  let some region := program.regions.find? (·.scope == rule.scope) | errorAt rule.origin .invalidCore "binding rule has no concurrent region"
  if let .labels labels := rule.selection then
    require (!labels.isEmpty && labels.eraseDups.length == labels.length) "invalid configuration instance labels" rule.origin
    for label in labels do
      require (region.statements.any (fun statement => statement.label == some label && match statement.node with
        | .instance instanceTemplate => instanceTemplate.target == .component rule.component
        | _ => false)) "configuration label denotes a different component or statement" rule.origin
  require (!rule.incremental || rule.generics.isSome || rule.ports.isSome) "incremental binding has no maps" rule.origin
  require (!rule.explicitOpen || (rule.target.isNone && rule.generics.isNone && rule.ports.isNone)) "open binding has an entity aspect or maps" rule.origin
  if let some target := rule.target then
    let entity ← match target with
      | .entity entity architecture =>
        require ((← library.names.getDeclaration entity).kind == .entity) "binding target is not an entity" rule.origin
        if let some architecture := architecture then require (library.index.units.any (fun unit => unit.declaration == architecture && unit.kind == .architecture && unit.primary == some entity)) "binding architecture belongs to a different entity" rule.origin
        pure entity
      | .configuration id =>
        let some cfg := program.configurations.find? (·.declaration == id) | errorAt rule.origin .invalidCore "binding configuration is missing"
        pure cfg.entity
      | .component _ => errorAt rule.origin .invalidCore "binding target cannot be a component"
    let some interface := (← library.names.getDeclaration entity).memberScope | errorAt rule.origin .invalidCore "binding target has no interface"
    if let some generics := rule.generics then validateAssociations library interface .generic_ generics (!rule.incremental)
    if let some ports := rule.ports then validateAssociations library interface .port ports (!rule.incremental)
  else if rule.incremental then
    let associations := rule.generics.getD [] ++ rule.ports.getD []
    let some first := associations.head? | errorAt rule.origin .invalidCore "incremental binding has no associations"
    let interface := (← library.names.getDeclaration first.formal).scope
    if let some generics := rule.generics then validateAssociations library interface .generic_ generics false
    if let some ports := rule.ports then validateAssociations library interface .port ports false

private def passive (program : Program) : Nat → List DeclId → List Behavior.Statement → Result Unit
  | 0, _, _ => errorAt {} .invalidBinding "passivity analysis exceeds call-depth resource bound"
  | fuel+1, active, statements => do
    for statement in statements do
      match statement.node with
      | .assignSignal .. | .force .. | .release .. => errorAt statement.origin .invalidBinding "entity statements must be passive"
      | .branch _ yes no => passive program fuel active (yes ++ no)
      | .case_ _ _ alternatives => passive program fuel active (alternatives.flatMap (·.statements))
      | .loop_ _ _ body => passive program fuel active body
      | .call id _ =>
        if !active.contains id && !nativeProcedure program.behavior.library id then
          let library := program.behavior.library
          let declaration ← library.names.getDeclaration id
          let original := declaration.completionOf.getD id
          let some body := program.behavior.bodies.find? (fun body => match body.owner with
            | .subprogram owner => owner == original || (library.names.declarations[owner.index]?).any (·.completionOf == some original)
            | _ => false) | errorAt statement.origin .invalidBinding "entity procedure call requires an analyzed passive body"
          passive program fuel (id :: active) body.statements
      | _ => pure ()

/-- Check the correspondence between source specifications and typed guarded targets. -/
private def validateDisconnections (program : Program) : Result Unit := do
  let library := program.behavior.library
  require (program.disconnections.size == library.index.disconnectionSites.size)
    "disconnection specification coverage mismatch"
  for spec in program.disconnections, site in library.index.disconnectionSites do
    require (spec.scope == site.scope && spec.others == View.hasToken "others" site.tree)
      "disconnection scope or wildcard mismatch" spec.delay.origin
    validateExpression library 1024 spec.delay
    require (spec.delay.type == Builtin.time && spec.delay.staticness != .dynamic)
      "invalid disconnection time" spec.delay.origin
    for target in spec.targets do
      validateExpression library 1024 target
      let some id := denotedObject target | errorAt target.origin .invalidCore "missing disconnection object"
      require ((← library.names.getDeclaration id).scope == spec.scope && (library.signalKind id).guarded)
        "invalid guarded signal owner" target.origin

/-- Validate the configuration roots, block selections and component bindings. -/
private def validateConfigurations (program : Program) : Result Unit := do
  let library := program.behavior.library
  require (program.bindingRules.length == library.index.configurationSites.size) "configuration specification coverage mismatch"
  require (program.configurations.size == (library.index.units.toList.filter (·.kind == .configuration)).length) "configuration declaration coverage mismatch"
  for cfg in program.configurations do
    require (library.index.units.any (fun unit => unit.kind == .configuration && unit.declaration == cfg.declaration)) "configuration has no source declaration"
    require (library.index.units.any (fun unit => unit.kind == .architecture && unit.declaration == cfg.architecture && unit.primary == some cfg.entity)) "configuration root entity/architecture mismatch"
    for (block,position) in cfg.blocks.zipIdx do
      require (!block.path.isEmpty) "empty configuration block path"
      require (!(cfg.blocks.take position).any (fun previous => previous.path.map (fun b => (b.scope,b.choice)) == block.path.map (fun b => (b.scope,b.choice)) && previous.ancestors == block.ancestors)) "duplicate block configuration"
      for selection in block.path do
        let _ ← scope library selection.scope
        if let some choice := selection.choice then
          match choice with
          | .value value => validateExpression library 1024 value; require (value.staticness != .dynamic) "non-static generate configuration selection"
          | .range range =>
            validateExpression library 1024 range.left
            validateExpression library 1024 range.right
            require (range.left.type == range.right.type && range.left.staticness != .dynamic && range.right.staticness != .dynamic) "non-static generate configuration range"
          | _ => require false "invalid generate configuration choice"
    for rule in cfg.rules do validateRule program rule
  for rule in program.bindingRules do validateRule program rule

/-- Check the selected interface before validating generic and port maps. -/
private def validateInstantiation (program : Program) (region : Region)
    (statement : Statement) (template : InstanceTemplate) : Result Unit := do
  let library := program.behavior.library
  let (id,expectedKind) := match template.target with | .entity id _ => (id,Names.DeclKind.entity) | .component id => (id,.component) | .configuration id => (id,.configuration)
  let declaration ← library.names.getDeclaration id
  require (declaration.kind == expectedKind) "instantiated unit has the wrong declaration kind" statement.origin
  let interfaceDecl ← if let .configuration id := template.target then
    let some configuration := program.configurations.find? (·.declaration == id) | errorAt statement.origin .invalidCore "instantiated configuration is missing"
    library.names.getDeclaration configuration.entity
  else if let some binding := template.specialized then do
    for candidate in binding :: template.configured.map Prod.snd do
      let ⟨component, original, entity, generics, ports⟩ := candidate
      require (component == binding.component) "mismatched generic component instance" statement.origin
      require ((← library.names.getDeclaration original).kind == .entity)
        "component binding requires an entity" statement.origin
      let some interfaceScope := (← library.names.getDeclaration entity).memberScope
        | errorAt statement.origin .invalidCore "missing specialized entity interface"
      if let some map := generics then validateAssociations library interfaceScope .generic_ map
      if let some map := ports then validateAssociations library interfaceScope .port map
      require (library.index.entityBindings.any fun b =>
        b.component == some component && b.original == original &&
        b.entity == entity && b.scope == region.scope)
        "component specialization is missing" statement.origin
    library.names.getDeclaration binding.component
  else pure declaration
  let some interfaceScope := interfaceDecl.memberScope | errorAt statement.origin .invalidCore "instantiated unit has no interface"
  validateAssociations library interfaceScope .generic_ template.generics
  validateAssociations library interfaceScope .port template.ports
  if let .entity entity (some architecture) := template.target then
    require (library.index.units.any (fun unit => unit.declaration == architecture && unit.kind == .architecture && unit.primary == some entity)) "direct entity architecture mismatch" statement.origin

/-- Check the scopes and static choices of all generate alternatives. -/
private def validateGenerate (program : Program) (region : Region) (statement : Statement) : Result Unit := do
  let library := program.behavior.library
  match statement.node with
  | .forGenerate id parameter range =>
    require ((← scope library id).kind == .generate && (← scope library id).parent == some region.scope) "for generate scope mismatch" statement.origin
    let parameter ← library.names.getDeclaration parameter
    require (parameter.kind == .loopParameter && parameter.scope == id) "generate parameter ownership mismatch" statement.origin
    validateExpression library 1024 range.left
    validateExpression library 1024 range.right
    require (range.left.type == range.right.type && discrete library range.left.type && range.left.staticness != .dynamic && range.right.staticness != .dynamic) "generate range is not static and discrete" statement.origin
  | .ifGenerate alternatives =>
    require (!alternatives.isEmpty) "if generate has no alternatives" statement.origin
    for (alternative,position) in alternatives.zipIdx do
      require ((← scope library alternative.scope).kind == .generate && (← scope library alternative.scope).parent == some region.scope) "generate alternative scope mismatch" statement.origin
      if let some condition := alternative.condition then
        validateExpression library 1024 condition
        require (condition.type == Builtin.boolean && condition.staticness != .dynamic) "if generate condition is not static boolean" condition.origin
      else require (position+1 == alternatives.length) "else generate alternative is not final" statement.origin
  | .caseGenerate selector alternatives =>
    require (selector.staticness != .dynamic) "case generate selector is not static" selector.origin
    for alternative in alternatives do require ((← scope library alternative.scope).parent == some region.scope) "case generate alternative scope mismatch" statement.origin
    Behavior.validateConcurrentStatement library region.scope {origin := statement.origin,node := .case_ false selector (alternatives.map fun a => {choices := a.choices,statements := []})}
  | _ => errorAt statement.origin .invalidCore "expected a generate statement"

/-- Check label ownership and the passivity restriction in entity statement parts. -/
private def validateStatementContext (program : Program) (region : Region) (statement : Statement) : Result Unit := do
  let library := program.behavior.library
  if let some label := statement.label then
    let label ← library.names.getDeclaration label
    require (label.kind == .label && label.scope == region.scope) "concurrent label scope mismatch" statement.origin
  if (← scope library region.scope).kind == .entity then
    match statement.node with
    | .process_ id =>
      let some body := program.behavior.bodies.find? (·.scope == id) | errorAt statement.origin .invalidCore "entity process body is missing"
      passive program 1024 [] body.statements
    | .equivalent code _ _ => passive program 1024 [] [code]
    | _ => errorAt statement.origin .invalidBinding "entity statement must be a passive process, assertion, or procedure call"

/-- Validate a statement in the region that owns its source label. -/
private def validateStatement (program : Program) (region : Region) (statement : Statement) : Result Unit := do
  let library := program.behavior.library
  validateStatementContext program region statement
  match statement.node with
  | .process_ id =>
    require ((← scope library id).parent == some region.scope && program.behavior.bodies.any (·.scope == id)) "process reference or owner mismatch" statement.origin
  | .equivalent code _ guard =>
    Behavior.validateConcurrentStatement library region.scope code
    validateConcurrentWaveforms library guard.isSome 1024 [code]
    if let some guard := guard then
      let .object object ← Behavior.binding library guard | errorAt statement.origin .invalidCore "guard is not an object"
      require (object.class_ == .signal && (← Behavior.subtype library object.subtype).base == Builtin.boolean) "guard is not boolean signal" statement.origin
  | .instance template => validateInstantiation program region statement template
  | .block_ id generics ports guard =>
    require ((← scope library id).kind == .block_ && (← scope library id).parent == some region.scope) "block scope mismatch" statement.origin
    validateAssociations library id .generic_ generics
    validateAssociations library id .port ports
    if let some (signal, value) := guard then
      let declaration ← library.names.getDeclaration signal
      require (declaration.scope == id && declaration.kind == .signal &&
        library.signalKind signal == .implicitGuard)
        "block guard declaration mismatch" statement.origin
      validateExpression library 1024 value
      require (value.type == Builtin.boolean) "non-boolean block guard" statement.origin
  | .forGenerate .. | .ifGenerate .. | .caseGenerate .. => validateGenerate program region statement

/-- Every concurrent source region is represented. This validates the typed
source templates, independently of hierarchy construction. -/
def validateProgram (program : Program) : Result Unit := do
  let library := program.behavior.library
  Behavior.validateProgram program.behavior
  for body in program.behavior.bodies do
    if body.owner matches .process_ _ .all then
      discard (allSensitivity program.behavior body.scope body.statements)
  validateDisconnections program
  validateConfigurations program
  let required := program.behavior.pendingConcurrent
  require (program.regions.size == required.length && (program.regions.toList.map (·.scope)).eraseDups.length == program.regions.size) "concurrent region coverage mismatch"
  for id in required do require (program.regions.any (·.scope == id)) "unresolved concurrent region"
  for region in program.regions do
    let _ ← scope library region.scope
    let some source := library.index.regions.find? (·.scope == region.scope) | errorAt {} .invalidCore "concurrent region has no source"
    let some tree := View.child? .concurrentStatements source.tree | errorAt {} .invalidCore "source has no concurrent statement part"
    require (region.statements.length == (View.nodes tree).length) "concurrent statement coverage mismatch"
    for statement in region.statements do
      validateStatement program region statement

private def validSubtype (design : Design) : Nat → SubtypeInstance → Result Unit
  | 0, _ => errorAt {} .invalidCore "elaborated subtype exceeds validation depth"
  | fuel+1, subtype => do
    let library := design.program.behavior.library
    let source ← Behavior.subtype library subtype.template
    require (source.base == subtype.type.template) "elaborated subtype nominal type mismatch"
    if let some owner := subtype.type.owner then require (owner.index < design.instances.size) "invalid nominal type owner"
    for child in subtype.components do validSubtype design fuel child
    match (library.types[source.base.index]!).shape with
    | .array indices _ => require (subtype.indices.length == indices.length && subtype.components.length == 1) "array subtype shape mismatch"
    | .record fields => require (subtype.components.length == fields.length && subtype.indices.isEmpty) "record subtype shape mismatch"
    | _ => require (subtype.components.isEmpty && subtype.indices.isEmpty) "scalar/access/file subtype has composite constraints"

private def validLeaf (design : Design) (leaf : SignalLeaf) : Result Unit := do
  let some object := design.objects[leaf.object.index]? | errorAt {} .invalidCore "invalid scalar signal object"
  require (object.class_ == .signal && (← objectLeaves design leaf.object).contains leaf) "invalid scalar signal path"

private def choiceMatches (design : Design) (owner : InstanceId) (value : Value) (choice : Choice) : Result Bool := do
  match choice with
  | .value expression => return (← evaluate design owner expression) == value
  | .range range =>
    let bounds ← evaluateBounds design owner range
    let some a := rank? bounds.left | return false
    let some b := rank? bounds.right | return false
    let some n := rank? value | return false
    return if bounds.direction == .to then a ≤ n && n ≤ b else b ≤ n && n ≤ a
  | .others => return true
  | .field _ => return false

/-- Recompute each generate choice and compare the selected child instances. -/
private def generateCoverage (design : Design) (owner : InstanceId)
    (statement : Statement) (children : List Instance) : Result Unit := do
  match statement.node with
  | .forGenerate scope parameter range =>
    let bounds ← evaluateBounds design owner range
    let some length := bounds.length | errorAt statement.origin .invalidCore "invalid generate bounds"
    let some first := rank? bounds.left | errorAt statement.origin .invalidCore "invalid generate bounds"
    require (children.length == length) "for generate instance count mismatch" statement.origin
    for (child,offset) in children.zipIdx do
      let index := if bounds.direction == .to then first+(offset : Int) else first-(offset : Int)
      let value := match bounds.left with | .enumeration _ => Value.enumeration index.toNat | _ => .number (Rat.ofInt index)
      require (child.kind == .generate && child.scopes == [scope] && child.generateValue == some value &&
        child.objects.any (fun id => (design.objects[id.index]?).any (fun object => object.declaration == parameter && object.initial == some value))) "for generate parameter or scope mismatch" statement.origin
  | .ifGenerate alternatives =>
    let mut expected := none
    for alternative in alternatives do
      let selected ← alternative.condition.mapM (evaluate design owner)
      if selected.getD (.enumeration 1) == .enumeration 1 then expected := some alternative.scope; break
    require (children.length == expected.toList.length && children.all (fun child => child.kind == .generate && child.scopes == expected.toList)) "if generate branch selection mismatch" statement.origin
  | .caseGenerate selector alternatives =>
    let value ← evaluate design owner selector
    let mut selected := none
    let mut otherwise := none
    for alternative in alternatives do
      for choice in alternative.choices do
        if choice == .others then otherwise := some alternative.scope
        else if ← choiceMatches design owner value choice then selected := some alternative.scope
    let expected := selected.orElse (fun _ => otherwise)
    require (expected.isSome && children.length == 1 && children.all (fun child => child.kind == .generate && child.scopes == expected.toList)) "case generate branch selection mismatch" statement.origin
  | _ => errorAt statement.origin .invalidCore "expected a generate statement"

/-- Check one source statement against its structural children or equivalent process. -/
private def statementCoverage (design : Design) (owner : InstanceId)
    (statement : Statement) (children : List Instance) (position : Nat) : Result Unit := do
  let inst := design.instances[owner.index]!
  match statement.node with
  | .equivalent code postponed guard =>
    let segment ← match statement.label with
      | some id => do
        let decl ← design.program.behavior.library.names.getDeclaration id
        pure decl.name.spelling
      | none => pure s!"$concurrent{position}"
    let path := inst.path ++ "." ++ segment
    let matching := design.processes.toList.filter fun p =>
      p.owner == owner && p.code == .equivalent code guard &&
        p.postponed == postponed && p.statementPath == some path && p.statementLabel == statement.label
    require (children.isEmpty && matching.length == 1)
      "concurrent process coverage mismatch" statement.origin
  | .process_ scope =>
    require (children.length == 1 && children.all (fun i => i.kind == .process_ && i.scopes == [scope])) "explicit process instance coverage mismatch" statement.origin
  | .instance target =>
    require (children.length == 1) "instantiation coverage mismatch" statement.origin
    match target.target with
    | .entity entity architecture =>
      require (children.all (fun i => match i.kind with | .entity e a => e == entity && architecture.all (· == a) | _ => false)) "direct entity binding mismatch" statement.origin
    | .configuration id =>
      let some cfg := design.program.configurations.find? (·.declaration == id) | errorAt statement.origin .invalidCore "missing instantiated configuration"
      require (children.all (fun child => child.kind == .entity cfg.entity cfg.architecture && child.configuration == some id)) "configuration instantiation mismatch" statement.origin
    | .component declaration =>
      require (children.all (fun i => i.kind == .component declaration || i.kind == .unbound declaration)) "component binding mismatch" statement.origin
  | .block_ scope _ _ guard =>
    require (children.length == 1 && children.all (fun i =>
      i.kind == .block_ && i.scopes == [scope] && i.guard == guard))
      "block or guard coverage mismatch" statement.origin
  | .forGenerate .. | .ifGenerate .. | .caseGenerate .. =>
    generateCoverage design owner statement children

/-- Check one-to-one coverage of active concurrent statements in each instance. -/
private def hierarchyCoverage (design : Design) : Result Unit := do
  for (inst,ownerIndex) in design.instances.toList.zipIdx do
    let owner : InstanceId := ⟨ownerIndex⟩
    for scopeId in inst.scopes do
      if let some region := design.program.regions.find? (·.scope == scopeId) then
        for (statement,position) in region.statements.zipIdx do
          let reference : SourceRef := {scope := scopeId,position}
          let children := inst.children.filterMap (fun child =>
            (design.instances[child.index]?).filter (·.source == some reference))
          statementCoverage design owner statement children position
    match inst.kind with
    | .component _ =>
      require (inst.children.length == 1) "bound component has no design entity"
      for id in inst.children do
        let some child := design.instances[id.index]? | errorAt {} .invalidCore "component child is missing"
        let .entity _ _ := child.kind | errorAt {} .invalidCore "component child is not a design entity"
    | .unbound _ =>
      require (inst.scopes.isEmpty && inst.objects.isEmpty && inst.children.isEmpty &&
        !design.processes.any (·.owner == owner)) "unbound component has elaborated state"
    | .process_ => require ((design.processes.toList.filter (·.owner == owner)).length == 1) "process instance has missing/extra process code"
    | _ => pure ()

private def validateConfigurationBlocks (design : Design) : Result Unit := do
  let library := design.program.behavior.library
  for (inst,index) in design.instances.toList.zipIdx do
    let owner : InstanceId := ⟨index⟩
    let some cfg := inst.configuration.bind (fun id => design.program.configurations.find? (·.declaration == id)) | continue
    let mut count := 0
    for block in cfg.blocks do
      if !configurationAncestorsMatch design owner block.ancestors then continue
      if let some last := block.path.getLast? then
        if inst.scopes.contains last.scope && (← configurationBlocksMatch design owner block.path) then count := count+1
        if let some choice := last.choice then
          let region ← scope library last.scope
          if region.parent.any inst.scopes.contains && (← configurationBlocksMatch design owner block.path.dropLast) then
            let some source := library.index.regions.find? (·.scope == last.scope) | errorAt last.origin .invalidCore "configured generate source is missing"
            let some parent := region.parent | errorAt last.origin .invalidCore "configured generate has no parent"
            let some containing := design.program.regions.find? (·.scope == parent) | errorAt last.origin .invalidCore "configured generate has no enclosing region"
            let some statement := containing.statements.find? (fun statement => match statement.node with
              | .forGenerate child _ _ => child == source.scope | _ => false) | errorAt last.origin .invalidCore "indexed generate configuration is not a for generate"
            let .forGenerate _ _ range := statement.node | errorAt last.origin .invalidCore "invalid indexed generate configuration"
            let requested ← match choice with
              | .value value => pure [← evaluate design owner value]
              | .range range =>
                let bounds ← evaluateBounds design owner range
                if bounds.length == some 0 then pure [] else pure [bounds.left,bounds.right]
              | _ => errorAt last.origin .invalidCore "invalid generate configuration choice"
            for value in requested do require (← configurationChoiceMatches design owner value (.range range)) "configured generate selection is outside the parameter range" last.origin
    require (count ≤ 1) "multiple block configurations apply to the same elaborated block"

/-- Verify hierarchy order and entity ownership before following child references. -/
private def validateInstances (design : Design) : Result Unit := do
  let library := design.program.behavior.library
  require (design.root.index == 0 && !design.instances.isEmpty) "invalid hierarchy root"
  for (inst,position) in design.instances.toList.zipIdx do
    if position == 0 then require inst.parent.isNone "root has a hierarchy parent"
    else
      let some parent := inst.parent | errorAt {} .invalidCore "non-root has no hierarchy parent"
      require (parent.index < position && design.instances[parent.index]!.children.contains ⟨position⟩) "hierarchy parent/order mismatch"
    if let some parent := inst.lexicalParent then require (parent.index < position) "invalid lexical parent/order"
    require (inst.children.eraseDups.length == inst.children.length && inst.objects.eraseDups.length == inst.objects.length) "duplicate instance members"
    for scopeId in inst.scopes do let _ ← scope library scopeId; pure ()
    for child in inst.children do require ((design.instances[child.index]?).any (·.parent == some ⟨position⟩)) "invalid hierarchy child"
    for object in inst.objects do require ((design.objects[object.index]?).any (·.owner == ⟨position⟩)) "invalid instance object"
    if let some reference := inst.source then
      let some region := design.program.regions.find? (·.scope == reference.scope) | errorAt {} .invalidCore "instance has an invalid source region"
      require (reference.position < region.statements.length) "invalid source statement reference"
    if let .entity entity architecture := inst.kind then
      let some e := library.index.units.find? (·.declaration == entity) | errorAt {} .invalidCore "instance entity does not exist"
      let some a := library.index.units.find? (·.declaration == architecture) | errorAt {} .invalidCore "instance architecture does not exist"
      require (e.kind == .entity && a.kind == .architecture && a.primary == some entity && inst.scopes == [e.scope,a.scope] && inst.lexicalParent.isNone) "entity/architecture instance mismatch"

/-- Walk the private declarations in the same order used to build the
frames. Count reachable receivers so stray child entries cannot be hidden. -/
private def validateReceiver (design : Design) : Nat → Receiver → ScopeId → Result Nat
  | 0, _, _ => errorAt {} .invalidCore "excessive protected nesting"
  | depth + 1, receiver, scope => do
    let library := design.program.behavior.library
    let some fields := design.initialMembers.get? receiver
      | errorAt {} .invalidCore "missing protected receiver"
    let mut remaining := fields
    let mut count := 1
    for id in library.names.scopes[scope.index]!.declarations.reverse do
      let some (.object source) := library.bindings[id.index]?.join | continue
      if source.class_ == .file then
        require (design.privateFiles.contains (receiver.child id)) "missing private file"
        continue
      let base := library.subtypes[source.subtype.index]!.base
      if let .protected_ _ child := library.types[base.index]!.shape then
        count := count + (← validateReceiver design depth (receiver.child id) child)
        continue
      let (key, field) :: rest := remaining | errorAt {} .invalidCore "missing private field"
      require (key == id && field.subtype.template == source.subtype) "private declaration mismatch"
      validSubtype design design.limits.maxDepth field.subtype
      require (valueInSubtype library design.limits.maxDepth field.subtype field.value) "invalid private field"
      remaining := rest
    require remaining.isEmpty "extra private fields"
    return count

/-- Validate storage passed from elaboration to simulation. An address
can be absent after DEALLOCATE. Live cells must retain their own types. -/
private def validateStorage (design : Design) : Result Unit := do
  let library := design.program.behavior.library
  let depth := design.limits.maxDepth
  for entry in design.initialHeap do
    let some cell := entry | continue
    validSubtype design depth cell.subtype
    require (valueInSubtype library depth cell.subtype cell.value) "invalid initial heap cell"
  let mut count := 0
  for (receiver, _) in design.initialMembers.toList do
    unless receiver.path.isEmpty do continue
    let some obj := design.objects[receiver.root]? | errorAt {} .invalidCore "missing protected object"
    let .protected_ _ scope := library.types[obj.subtype.type.template.index]!.shape
      | errorAt {} .invalidCore "private fields require a protected receiver"
    count := count + (← validateReceiver design depth receiver scope)
  require (count == design.initialMembers.size) "unreachable private receiver"
  let mut handles : Std.HashSet Nat := {}
  for (field, key) in design.privateFiles.toList do
    let id :: path := field.path | errorAt {} .invalidCore "private file has no parent"
    require (design.initialMembers.contains {field with path}) "missing file owner"
    let .object obj ← Behavior.binding library ⟨id⟩ | errorAt {} .invalidCore "missing file declaration"
    require (obj.class_ == .file && key >= 3 && key % 2 == 1 &&
      key < privateHandle design.privateFiles.size && !handles.contains key) "invalid private file handle"
    handles := handles.insert key

/-- Validate object owners, instance-qualified subtypes and initial values. -/
private def validateObjects (design : Design) : Result Unit := do
  let library := design.program.behavior.library
  for (object,position) in design.objects.toList.zipIdx do
    let declaration ← library.names.getDeclaration object.declaration
    let .object source ← Behavior.binding library object.declaration | errorAt {} .invalidCore "elaborated object has no source binding"
    require ((design.instances[object.owner.index]?).any (fun owner => owner.objects.contains ⟨position⟩ &&
      (owner.scopes.contains declaration.scope || owner.packages.any (·.1 == declaration.scope) ||
       (object.owner == design.root && owner.libraryPackages.any (·.1 == declaration.scope))))) "object scope/owner mismatch"
    require (object.class_ == source.class_) "object class differs from declaration"
    validSubtype design design.limits.maxDepth object.subtype
    require (object.subtype.type == typeIdentity design object.owner (library.subtypes[source.subtype.index]!).base) "object has the wrong instance-qualified nominal type"
    if let some value := object.initial then require (valueInSubtype library 1024 object.subtype value) "object initial value violates elaborated subtype"
    if let some actual := object.actual then
      require (actual.owner.index < design.instances.size) "invalid association expression owner"
      validateExpression library 1024 actual.expression

/-- Check port endpoints, conversion expressions and direct connection cycles. -/
private def validateConnections (design : Design) : Result Unit := do
  let library := design.program.behavior.library
  for connection in design.converted do
    let some formal := design.objects[connection.formal.index]?
      | errorAt {} .invalidCore "missing converted formal"
    let some actual := design.objects[connection.actual.index]?
      | errorAt {} .invalidCore "missing conversion actual"
    require (connection.actual.index < connection.formal.index && formal.class_ == .signal &&
      actual.class_ == .signal && connection.caller.index < design.instances.size)
      "invalid converted port connection"
    validateExpression library 1024 connection.actualName
    let (root, selection) ← convertedActual design connection.caller connection.actualName
    require (selection == connection.selection && root == connection.actual)
      "invalid converted actual selection"
    let input := connection.formalName
    validateExpression library 1024 input
    require (denotedObject input == some formal.declaration &&
      (← selectFormal design formal.owner input) == connection.formalView)
      "invalid converted formal selection"
    let .object obj ← Behavior.binding library formal.declaration
      | errorAt input.origin .invalidCore "expected a port"
    require (obj.mode != .linkage) "linkage has no signal transfer" input.origin
    validateConversion library connection.conversion obj.mode input connection.actualName input.origin
  for connection in design.connections do
    validLeaf design connection.formal
    validLeaf design connection.actual
    require (connection.formal != connection.actual) "self-referential port connection"
    require ((scalarSubtype design connection.formal).map (·.type) == (scalarSubtype design connection.actual).map (·.type)) "connected scalar nominal types differ"
  let leaves := design.connections.toList.map (·.formal) ++
    design.converted.toList.flatMap (·.formalView.leaves)
  require (leaves.eraseDups.length == leaves.length) "one formal leaf has multiple bindings"
  for connection in design.connections do
    let mut current := connection.actual
    let mut visited := [connection.formal]
    for _ in [:design.connections.size+1] do
      require (!visited.contains current) "cyclic port connection"
      visited := current :: visited
      let some next := design.connections.find? (·.formal == current) | break
      current := next.actual

/-- Verify that process code and sensitivity agree with the original statement. -/
private def validateProcesses (design : Design) : Result Unit := do
  let library := design.program.behavior.library
  for process in design.processes do
    require (process.owner.index < design.instances.size) "invalid process owner"
    unless process.code matches .equivalent .. do
      require (process.statementPath.isNone && process.statementLabel.isNone)
        "unexpected concurrent statement label or path"
    match process.code with
    | .body scopeId =>
      let some body := design.program.behavior.bodies.find? (·.scope == scopeId) | errorAt {} .invalidCore "process body is missing"
      require (design.instances[process.owner.index]!.scopes.contains scopeId && body.owner == .process_ process.postponed process.sensitivity) "process body ownership or suspension mismatch"
    | .equivalent statement guard =>
      Behavior.validateConcurrentStatement library design.instances[process.owner.index]!.scopes.getLast! statement
      require (process.sensitivity == equivalentSensitivity library statement guard) "concurrent equivalent process sensitivity mismatch"
    | .association target selection actual =>
      require (target.index < design.objects.size && actual.owner.index < design.instances.size) "invalid implicit association process"
      validateExpression library 1024 actual.expression
      validateExpression library 1024 selection
      require (process.sensitivity == associationSensitivity library actual.expression && !process.postponed) "implicit association process sensitivity mismatch"

/-- Structural, nominal-type, connection, and driver invariants of the elaborated
hierarchy. Acceptance is a stage invariant, not a simulation/timing theorem. -/
def validateDesign (design : Design) : Result Unit := do
  validateProgram design.program
  validateInstances design
  validateObjects design
  validateStorage design
  validateConnections design
  validateProcesses design
  hierarchyCoverage design
  validateConfigurationBlocks design
  let expected ← disconnectionDelays design
  require (expected.size == design.disconnectDelays.size &&
    expected.toList.all (fun (key, time) => design.disconnectDelays[key]? == some time))
    "disconnection delays differ from the elaborated specifications"
  require (design.drivers == (← discoverDrivers design)) "driver set differs from process targets"
  for driver in design.drivers do validLeaf design driver.target
  checkDriverConflicts design

def WellFormed (design : Design) : Prop := validateDesign design = .ok ()
structure CheckedDesign where
  design : Design
  wellFormed : WellFormed design

def checkDesign (design : Design) : Result CheckedDesign :=
  match proof : validateDesign design with
  | .ok () => .ok ⟨design,proof⟩
  | .error errors => .error errors

end LeanVHDL.ResolvedCore.Semantic.Concurrent
