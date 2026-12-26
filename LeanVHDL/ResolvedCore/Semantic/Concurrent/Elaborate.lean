/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Analyze
import LeanVHDL.ResolvedCore.Semantic.Concurrent.External
import LeanVHDL.ResolvedCore.Semantic.Concurrent.Sensitivity

/-!
# Elaborating the instance hierarchy

The hierarchy elaborator expands a concurrent program from a selected entity or
configuration. It specializes generic values and subtype bounds, selects architectures and
generate alternatives, and creates the objects and processes of each instance.

Port associations retain the caller's context for actual expressions and the new instance's
context for formal defaults. The resulting hierarchy is the input to driver discovery.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

/-- Thread the growing hierarchy through elaboration, stopping on diagnostics. -/
private abbrev Build := StateT Design (ReaderT (Option Nat) Initializing)

/-- Report a diagnostic at the original VHDL source position. -/
private def fail (origin : Origin) (code : ErrorCode) (message : String) : Build α := liftM (errorAt origin code message)

/-- Read the typed source library shared by all instances. -/
private def library : Build Library := return (← get).program.behavior.library

/-- Look up a source declaration by its stable identifier. -/
private def declaration (id : DeclId) : Build Names.Declaration := do (← library).names.getDeclaration id

/-- Require an object binding before allocating an instance-local value. -/
private def getObject (id : DeclId) : Build Semantic.Object := do
  let .object object ← Behavior.binding (← library) id | fail {} .invalidCore "declaration is not an object"
  return object

/-- Find the indexed unit that supplies an entity or architecture scope. -/
private def unit (id : DeclId) : Build Units.IndexedUnit := do
  let some unit := (← library).index.units.find? (·.declaration == id) | fail {} .invalidBinding "design unit is not indexed"
  return unit

/-- Register an instance and its parent link, inheriting any enclosing configuration. -/
private def newInstance (value : Instance) : Build InstanceId := do
  let design ← get
  if design.instances.size ≥ design.limits.maxInstances then fail {} .recursiveHierarchy "elaboration instance resource bound exceeded"
  let id : InstanceId := ⟨design.instances.size⟩
  let configuration := value.configuration.orElse (fun _ => value.parent.bind (fun parent => (design.instances[parent.index]?).bind (·.configuration)))
  let value := {value with configuration}
  modify fun design => {design with instances := design.instances.push value}
  if let some parent := value.parent then
    modify fun design => {design with instances := design.instances.modify parent.index (fun p => {p with children := p.children ++ [id]})}
  return id

/-- Check the specialized subtype before installing the object in its owning instance. -/
private def addObject (owner : InstanceId) (id : DeclId) (subtype : SubtypeInstance) (initial : Option Value)
    (actual : Option BoundExpr := none) : Build ObjectId := do
  let source ← getObject id
  if let some value := initial then
    if !valueInSubtype (← library) 1024 subtype value then fail (← declaration id).origin .typeMismatch "elaborated initial/generic value violates its subtype"
  let index : ObjectId := ⟨(← get).objects.size⟩
  modify fun design => {design with
    objects := design.objects.push {declaration := id,owner,subtype,initial,actual,class_ := source.class_}
    instances := design.instances.modify owner.index (fun node => {node with objects := node.objects ++ [index]})}
  if source.class_ == .signal && source.signalKind.guarded then
    let design ← get
    for leaf in ← objectLeaves design index do
      unless resolvedLeaf design leaf do
        fail (← declaration id).origin .typeMismatch "guarded signals require a resolution function"
  return index

/-- Resolve a signal selection in the current instance environment. -/
private def selected (owner : InstanceId) (expression : Expr) : Build Selected := do selectSignal (← get) owner expression

/-- Allocate the process identifier used later for driver discovery. -/
private def addProcess (value : Process) : Build ProcessId := do
  let id : ProcessId := ⟨(← get).processes.size⟩
  modify fun design => {design with processes := design.processes.push value}
  return id

/-- Execute the initializer once for its value and messages. Queries
used to infer bounds do not commit a second copy of the messages. -/
private def initialValue (owner : InstanceId) (path : String) (value : Expr) : Build Value := do
  let (result, design) ← evaluateInitializerUntil (← get) owner path value (← read)
  set design
  return result

/-- Evaluate a declared constraint once and commit effects before the
object's default expression. Unconstrained arrays still use actual bounds. -/
private def declaredSubtype (owner : InstanceId) (path : String) (sid : SubtypeId)
    (inferred : Option SubtypeInstance := none) : Build SubtypeInstance := do
  let (value, design) ← initializeSubtype (← get) owner path sid inferred (← read)
  set design
  return value

/-- Generic actuals execute in the caller, defaults in the new instance.
Use that instance's path to attribute reports before any process starts. -/
private def interfaceValue (owner : InstanceId) (expression : Expr) : Build Value := do
  initialValue owner (← get).instances[owner.index]!.path expression

/-- An anonymous signal evaluates its actual during simulation. A preview
may supply an initial value but must not publish that evaluation's reports. -/
private def inputValue (caller : InstanceId) (expression : Expr) (inertial : Bool) :
    Build (Option Value) := do
  if inertial || expression.staticness == .dynamic then
    return (evaluate (← get) caller expression).toOption
  return some (← interfaceValue caller expression)

/-- Store both endpoint views. A conversion can connect different shapes
and can cover only part of either object, so zipping scalar leaves would
lose the function's argument bounds. -/
private def connectConversion (caller : InstanceId) (formal : ObjectId)
    (formalName : Expr) (formalView : Selected) (actualName : Expr) (conversion : PortConversion) :
    Build Unit := do
  let (actual, selection) ← convertedActual (← get) caller actualName
  modify fun d => {d with converted := d.converted.push {
    formal, formalName, formalView, actualName, actual, selection, caller, conversion}}

/-- Assemble individual associations by scalar leaf, preserving each output default.
Reject overlapping selections and gaps in coverage. -/
private def partialInterface (owner scopeCaller : InstanceId) (id : DeclId) (kind : Names.DeclKind)
    (entries : List Association) : Build Unit := do
  let source ← getObject id
  let library ← library
  let sourceSubtype := library.subtypes[source.subtype.index]!
  let mut inferred : Option SubtypeInstance := none
  if let .array [index] element := (library.types[sourceSubtype.base.index]!).shape then
    if let .array [none] := sourceSubtype.constraint then
      let mut points : List (Int × Value) := []
      for entry in entries do
        match entry.selection.term with
        | .index _ [index] =>
          let value ← evaluate (← get) owner index
          let some n := rank? value | fail entry.origin .invalidPortMap "formal index must be static and discrete"
          points := points ++ [(n,value)]
        | .slice _ range =>
          let range ← evaluateBounds (← get) owner range
          for value in [range.left,range.right] do
            let some n := rank? value | fail entry.origin .invalidPortMap "formal bounds must be static and discrete"
            points := points ++ [(n,value)]
        | _ => fail entry.origin .unsupported "unconstrained individual formal requires an indexed name or slice"
      let some first := points.head? | fail {} .invalidPortMap "empty individual association"
      let low := points.foldl (fun a b => if a.1 ≤ b.1 then a else b) first
      let high := points.foldl (fun a b => if a.1 ≥ b.1 then a else b) first
      let direction := match (library.subtypes[index.index]!).constraint with | .scalar r => r.direction | _ => Direction.to
      let bounds : Bounds := {left := if direction == .to then low.2 else high.2,right := if direction == .to then high.2 else low.2,direction}
      inferred := some {template := source.subtype,type := typeIdentity (← get) owner sourceSubtype.base,indices := [bounds],components := [← specialize (← get) owner element]}
  let subtype ← declaredSubtype owner (← get).instances[owner.index]!.path source.subtype inferred
  let initial ← if kind == .port && source.mode != .in_ then
      source.initial.mapM (interfaceValue owner)
    else pure none
  let initial ← if initial.isSome then pure initial else initialDefault (← get) owner subtype
  let oid ← addObject owner id subtype initial
  let mut covered : List SignalLeaf := []
  for entry in entries do
    let formal ← selectFormal (← get) owner entry.selection
    for leaf in formal.leaves do
      if covered.contains leaf then fail entry.origin .invalidPortMap "overlapping individual formal associations"
      covered := leaf :: covered
    let .expression expression := entry.actual | fail entry.origin .invalidPortMap "individual formal cannot be open or defaulted"
    if let some conversion := entry.conversion then
      if source.mode != .linkage then
        connectConversion scopeCaller oid entry.selection formal expression conversion
    else if kind == .generic_ then
      let value ← interfaceValue scopeCaller expression
      if !valueInSubtype library 1024 formal.subtype value then fail entry.origin .typeMismatch "individual generic value violates formal subtype"
      let updated ← updateSelection (← get) oid formal value
      modify fun d => {d with objects := d.objects.modify oid.index (fun o => {o with initial := updated})}
    else
      let design ← get
      let selection := if entry.inertial then errorAt entry.origin .invalidPortMap "inertial actual introduces an anonymous signal" else selectSignal design scopeCaller expression
      match selection with
      | .ok actual =>
        if !compatible 1024 formal.subtype actual.subtype then fail entry.origin .typeMismatch "individual port association type/bounds mismatch"
        for (formal,actual) in formal.leaves.zip actual.leaves do modify fun d => {d with connections := d.connections.push {formal,actual}}
      | .error errors =>
        if source.mode != .in_ then throwThe Diagnostics errors
        if entry.inertial || expression.staticness == .dynamic then
          let _ ← addProcess {owner,code := .association oid entry.selection {owner := scopeCaller,expression},postponed := false,sensitivity := associationSensitivity library expression}
          pure ()
      if source.mode != .in_ then continue
      if let some value ← inputValue scopeCaller expression entry.inertial then
        if !valueInSubtype library 1024 formal.subtype value then fail entry.origin .typeMismatch "individual actual violates formal subtype"
        let updated ← updateSelection (← get) oid formal value
        modify fun d => {d with objects := d.objects.modify oid.index (fun o => {o with initial := updated})}
  let leaves ← objectLeaves (← get) oid
  if !leaves.all covered.contains then fail (← declaration id).origin .invalidPortMap "individual associations do not cover the complete formal"
  if kind == .generic_ && ((← get).objects[oid.index]!).initial.isNone then fail {} .unsupported "generic aggregate value could not be assembled"

/-- An outward function constrains the port through its parameter. An
inward function supplies its result subtype. A type conversion in either
direction uses the named subtype (§5.3.2.2). -/
private def conversionMark (library : Library) (expr : Expr) (outward : Bool) :
    Result SubtypeId := do
  if let .call (.declaration id) _ := expr.term then
    let .callable fn ← Behavior.binding library id
      | errorAt expr.origin .invalidCore "port converter has no profile"
    if outward then
      let [param] := fn.parameters | errorAt expr.origin .invalidCore "expected a unary converter"
      return param.subtype
    if let some result := fn.result then return result
  if let .convert .. := expr.term then
    if let some sid := expr.subtype then return sid
  errorAt expr.origin .invalidCore "missing port conversion subtype"

/-- Fill only ranges left open in the formal. The two sides of an INOUT
or LINKAGE association independently determine those same ranges. -/
private def convertedSubtype (caller : InstanceId) (formal : SubtypeInstance)
    (conversion : PortConversion) (actual : Expr) (origin : Origin) : Build SubtypeInstance := do
  let lib ← library
  if !formal.needsBounds lib then return formal
  let mut result := none
  for (outward, expr) in [(true, conversion.outward), (false, conversion.inward)] do
    let some expr := expr | continue
    let source ← if (denotedObject expr).isSome then do
        let (_, selected) ← convertedActual (← get) caller actual
        pure selected.subtype
      else do
        let sid ← conversionMark lib expr outward
        specialize (← get) caller sid
    let candidate := formal.fromActual source
    if candidate.needsBounds lib then
      fail origin .invalidPortMap "port conversion must constrain every open index range"
    if result.any (· != candidate) then
      fail origin .invalidPortMap "port conversions determine different index ranges"
    result := some candidate
  return result.getD formal

/-- Resolve the value and bounds of a whole interface object. A driving
port keeps its own default even when the caller's signal is initialized.
A top-level generic may have no association entry at all. -/
private def wholeInterface (owner caller : InstanceId) (kind : Names.DeclKind)
    (source : Semantic.Object) (entry : Option Association) :
    Build (Option Value × Option SubtypeInstance × Option BoundExpr) := do
  let design ← get
  let actual : Option Actual := entry.map (fun (item : Association) => item.actual)
  match actual with
  | some (.expression expression) =>
    let inferred := if entry.any (·.conversion.isSome) then none
      else (inferExpressionSubtype design caller expression).toOption
    let value ← if kind == .generic_ then some <$> interfaceValue caller expression
      else if source.mode == .in_ && !entry.any (·.conversion.isSome) then
        inputValue caller expression (entry.any (·.inertial))
      else source.initial.mapM (interfaceValue owner)
    return (value, inferred, some {owner := caller, expression})
  | some (.default_ expression) =>
    let value ← interfaceValue owner expression
    return (some value, (inferExpressionSubtype design owner expression).toOption, none)
  | _ =>
    let value ← source.initial.mapM (interfaceValue owner)
    let inferred := source.initial.bind fun e => (inferExpressionSubtype design owner e).toOption
    return (value, inferred, none)

/-- Specialize formals in declaration order. Evaluate actuals in the caller and
formal defaults in the new instance, where earlier generic bindings are visible. -/
private def newInterface (owner : InstanceId) (scope : ScopeId) (caller : InstanceId)
    (kind : Names.DeclKind) (associations : List Association) (root : Bool := false) : Build Unit := do
  let formals := interface (← library) scope kind
  for id in formals do
    let source ← getObject id
    let entries := associations.filter (·.formal == id)
    if entries.length > 1 || entries.any (fun a => match a.selection.term with | .reference _ => false | _ => true) then
      partialInterface owner caller id kind entries
      continue
    let (value, inferred, bound) ← wholeInterface owner caller kind source entries.head?
    let subtype ← declaredSubtype owner (← get).instances[owner.index]!.path source.subtype inferred
    let subtype ← match entries.head?.bind (·.conversion), bound with
      | some conversion, some actual =>
        convertedSubtype caller subtype conversion actual.expression actual.expression.origin
      | _, _ => pure subtype
    if subtype.needsBounds (← library) then
      fail (← declaration id).origin .invalidPortMap "unconstrained interface requires actual bounds or a default"
    if kind == .generic_ && value.isNone then fail (← declaration id).origin .invalidPortMap "generic requires an actual or default value"
    let value ← if value.isSome then pure value else initialDefault (← get) owner subtype
    let oid ← addObject owner id subtype value bound
    if kind == .port && !root then
      if let some bound := bound then
        let design ← get
        if let entry :: _ := entries then
          if let some conversion := entry.conversion then
            if source.mode != .linkage then
              let formalView := {subtype, leaves := ← objectLeaves design oid : Selected}
              connectConversion caller oid entry.selection formalView bound.expression conversion
            continue
        let inertial := entries.head?.any (·.inertial)
        let selection := if inertial then errorAt bound.expression.origin .invalidPortMap "inertial actual introduces an anonymous signal" else selectSignal design bound.owner bound.expression
        match selection with
        | .ok selected =>
          if !compatible 1024 subtype selected.subtype then fail bound.expression.origin .typeMismatch "port actual has incompatible nominal type or elaborated bounds"
          let leaves ← objectLeaves design oid
          if leaves.length != selected.leaves.length then fail bound.expression.origin .invalidPortMap "port leaf-count mismatch"
          for (formal,actual) in leaves.zip selected.leaves do
            modify fun design => {design with connections := design.connections.push {formal,actual}}
        | .error errors =>
          if source.mode != .in_ then throwThe Diagnostics errors
          if inertial || bound.expression.staticness == .dynamic then
            let _ ← addProcess {owner,code := .association oid entries.head!.selection bound,postponed := false,sensitivity := associationSensitivity design.program.behavior.library bound.expression}
            pure ()

/-- Compare elaborated bounds, ignoring source syntax and the identity
of the subtype declaration itself (§6.5.7.2). -/
private def matchingSubtype : Nat → SubtypeInstance → SubtypeInstance → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    a.type == b.type && a.scalarRange == b.scalarRange && a.indices == b.indices &&
      a.components.length == b.components.length &&
      (a.components.zip b.components).all fun (x, y) => matchingSubtype fuel x y

/-- A function call or an enclosing generic can determine the value in
a constrained package map. Check it once the owner has its bindings. -/
private def checkPackageMaps (owner : InstanceId) (scope : ScopeId) : Build Unit := do
  let lib ← library
  for check in lib.pendingMaps do
    if check.scope != scope then continue
    let design ← get
    let origin := (← declaration check.supplied).origin
    let same ← match ← Behavior.binding lib check.required, ← Behavior.binding lib check.supplied with
      | .object a, .object b => do
        let some left := a.initial | fail origin .invalidCore "missing package constraint"
        let some right := b.initial | fail origin .invalidCore "missing package actual"
        pure ((← evaluate design owner left) == (← evaluate design owner right))
      | .subtype a, .subtype b => do
        pure (matchingSubtype design.limits.maxDepth (← specialize design owner a)
          (← specialize design owner b))
      | _, _ => fail origin .invalidCore "invalid deferred package comparison"
    unless same do fail origin .typeMismatch "actual does not match the interface package generic map"

/-- Bodies completed inside another package body are scheduled at their
own lexical site. All other bodies follow their specification directly. -/
private def packageBodies (lib : Library) (scope : ScopeId) : List ScopeId :=
  lib.index.regions.toList.filterMap fun region => do
    guard (lib.index.packageSpecification? region.scope == some scope)
    guard (!lib.index.nestedBodies.any (fun body => !body.specialized && body.scope == region.scope))
    return region.scope

/-- Merge implicit declarations with the source order. Alias pathnames
must resolve before their aliases, including unused declarations. -/
private def orderedLocals (lib : Library) (scope : ScopeId) :
    List (DeclId × Option ScopeId) := Id.run do
  let ids := lib.names.scopes[scope.index]!.declarations
  let bodies := lib.index.nestedBodies.toList.filter (fun b => !b.specialized && b.site.scope == scope)
  if lib.externals.isEmpty && lib.captures.isEmpty && bodies.isEmpty then
    return ids.map (·, none)
  let order := fun id =>
    let before := (lib.externals.find? (·.proxy == id)).map (·.point.before)
    (before.orElse fun _ => lib.captures.lookup id).getD lib.names.declarations[id.index]!.ordinal
  let entries := ids.map fun id => (order id, id, none)
  let nested := bodies.map fun b => (b.site.before, b.declaration, some b.scope)
  let sorted := (entries ++ nested).mergeSort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2.1.index ≥ b.2.1.index)
  return sorted.map Prod.snd

/-- Resolve references in statements once all concurrent regions exist.
Declarations and initializers instead resolve as each region is elaborated. -/
private def bindStatements (design : Design) : Result Design := do
  let lib := design.program.behavior.library
  let mut result := design
  for ext in lib.externals do
    unless ext.deferred do continue
    let mut scope := ext.point.scope
    for _ in [:lib.names.scopes.size] do
      let region := lib.names.scopes[scope.index]!
      unless [.loop_, .subprogram].contains region.kind do break
      let some parent := region.parent | break
      scope := parent
    for inst in design.instances, i in [:design.instances.size] do
      if inst.scopes.contains scope || (inst.packages ++ inst.libraryPackages).any (·.1 == scope) then
        result ← External.bind result ⟨i⟩ ext
  return result

/-- A deferred constant takes its value at its full declaration. Static
package constants can stay in the library unless a name requires storage.
A computed initializer must execute once even if the constant is unused. -/
private def packageStorage (lib : Library) (id : DeclId) (obj : Semantic.Object) : Bool :=
  if obj.class_ != .constant then [.signal, .file, .variable].contains obj.class_
  else if lib.constantCompletions.any (·.2 == id) then false
  else
    let name := lib.names.declarations[id.index]!.name.key
    lib.externals.any (·.name.key == name) || (lib.captures.lookup id).isSome ||
      obj.initial.any fun value => (staticValue lib value).isNone

/-- Allocate the object under its public identity. References to its
completion inside the package body share the same stored value. -/
private def localObject (owner : InstanceId) (path : String) (id : DeclId)
    (source : Semantic.Object) : Build Unit := do
  let lib ← library
  if source.class_ == .file && (textIOName? lib id).isSome then return
  if [.generic_, .parameter, .field, .loopParameter].contains source.class_ ||
      (← declaration id).kind == .port then return
  let inferred ← source.initial.mapM fun expression => do
    return (inferExpressionSubtype (← get) owner expression).toOption
  let subtype ← declaredSubtype owner path source.subtype inferred.join
  let initial ← if source.class_ == .variable && source.initial.any (·.staticness == .dynamic) then
      pure none
    else if let some expression := source.initial then
      pure (some (← initialValue owner path expression))
    else initialDefault (← get) owner subtype
  let publicId := (lib.constantCompletions.lookup id).getD id
  let object ← addObject owner publicId subtype initial
  if source.class_ == .file then
    set (← initializeFileUntil (← get) owner path object source.opening (← read))
  if let .protected_ _ scope := lib.types[subtype.type.template.index]!.shape then
    set (← initializeReceiverUntil (← get) owner path object scope (← read))

/-- A named constraint belongs to its declaration. Leave open dimensions
for later specialization with the bounds of an actual object. -/
private def localSubtype (owner : InstanceId) (path : String) (sid : SubtypeId) : Build Unit := do
  unless declaresBounds (← library) sid do return
  let subtype ← declaredSubtype owner path sid
  modify fun d => {d with subtypeBounds := d.subtypeBounds.insert (owner.index, sid.index) subtype}

/-- Allocate declarations in source order. A package has one storage
location per enclosing instance, or one for the entire library. -/
private partial def locals (owner : InstanceId) (scope : ScopeId)
    (packagePath : Option String := none) (shared := false) : Build Unit := do
  checkPackageMaps owner scope
  let inst := (← get).instances[owner.index]!
  if let some path := packagePath then
    let table := if shared then inst.libraryPackages else inst.packages
    if table.any (·.1 == scope) then return
    let entries := (scope, path) :: table
    modify fun design => {design with instances := design.instances.modify owner.index fun node =>
      if shared then {node with libraryPackages := entries} else {node with packages := entries}}
  let lib ← library
  for (id, completion) in orderedLocals lib scope do
    if let some ext := lib.externals.find? (·.proxy == id) then
      unless ext.deferred do set (← External.bind (← get) owner ext)
      continue
    let decl ← declaration id
    if decl.kind == .package_ then
      let some members := decl.memberScope | continue
      let some site := lib.index.declarations.find? (·.declaration == id) | continue
      if site.tree.kind? == some .interfacePackage || Generics.uninstantiated site.tree then
        continue
      let path := packagePath.getD inst.path ++ "." ++ decl.name.spelling
      if let some body := completion then
        locals owner body (some path) shared
        continue
      locals owner members (some path) shared
      for body in packageBodies lib members do locals owner body (some path) shared
      continue
    let entry : Option Binding := lib.bindings[id.index]?.join
    if let some (.subtype sid) := entry then
      if decl.kind == .subtype_ || decl.kind == .type_ then
        localSubtype owner (packagePath.getD inst.path) sid
    if let some (.object source) := entry then
      if packagePath.isSome && !packageStorage lib id source then continue
      localObject owner (packagePath.getD inst.path) id source

/-- Elaborate library package signals once, before any entity consumes
them. A generic declaration has no storage until it is instantiated. -/
private def libraryPackages (root : InstanceId) : Build Unit := do
  let lib ← library
  for pkg in lib.index.units do
    unless [.package_, .packageInstance].contains pkg.kind do continue
    if Generics.uninstantiated pkg.tree then continue
    checkPackageMaps root pkg.contextScope
    let path := (← declaration pkg.library).name.spelling ++ "." ++
      (← declaration pkg.declaration).name.spelling
    locals root pkg.scope (some path) true
    for body in packageBodies lib pkg.scope do locals root body (some path) true

/-- Check an explicit architecture or find the most recently analyzed one. -/
private def latestArchitecture (entity : DeclId) (explicit : Option DeclId) : Build DeclId := do
  if let some id := explicit then
    let architecture ← unit id
    if architecture.kind != .architecture || architecture.primary != some entity then fail architecture.origin .invalidBinding "architecture/entity mismatch"
    return id
  let library ← library
  let candidates := library.index.units.toList.filter (fun unit => unit.kind == .architecture && unit.primary == some entity)
  let some newest := candidates.foldl (fun best current => match best with
    | none => some current
    | some previous => if (library.names.declarations[current.declaration.index]!).ordinal > (library.names.declarations[previous.declaration.index]!).ordinal then some current else best) none
    | fail (← declaration entity).origin .invalidBinding "bound entity has no architecture"
  return newest.declaration

/-- Look up the default entity for a component declaration. -/
private def defaultEntity (component : DeclId) : Build (Option DeclId) := do
  let source ← declaration component
  let library ← library
  let candidates := (library.names.potentialCandidates (library.names.point source.scope) source.name).toOption |>.getD []
  if let some entity := candidates.find? (fun id => (library.names.declarations[id.index]?).any (·.kind == .entity)) then return some entity
  let mut scope := some source.scope
  for _ in [:library.names.scopes.size+1] do
    let some current := scope | break
    if let some owner := library.index.units.find? (·.scope == current) then
      let matching :=  library.index.units.toList.filter (fun unit => unit.kind == .entity && unit.library == owner.library &&
        (library.names.declarations[unit.declaration.index]!).name.key == source.name.key)
      return matching.head?.map (·.declaration)
    scope := (library.names.scopes[current.index]?).bind (·.parent)
  return none

/-- Match component and entity interfaces, filling omitted formals where allowed. -/
private def defaultMap (component entity : DeclId) (kind : Names.DeclKind) : Build (List Association) := do
  let library ← library
  let some localScope := (library.names.declarations[component.index]!).memberScope | fail {} .invalidCore "component has no interface"
  let some formalScope := (library.names.declarations[entity.index]!).memberScope | fail {} .invalidCore "entity has no interface"
  let locals := interface library localScope kind
  let formals := interface library formalScope kind
  let mut result := []
  for localId in locals do
    let localDecl := library.names.declarations[localId.index]!
    let some formal := formals.find? (fun id => (library.names.declarations[id.index]!).name.key == localDecl.name.key)
      | fail localDecl.origin .invalidBinding "component interface has no same-named entity formal"
    let source ← getObject localId
    let target ← getObject formal
    let a := (library.subtypes[source.subtype.index]!).base
    let b := (library.subtypes[target.subtype.index]!).base
    if a != b || (target.mode != .linkage && (source.mode == .linkage || (target.mode != .in_ && source.mode == .in_))) then fail localDecl.origin .invalidBinding "component/entity interface type or mode mismatch"
    result := result ++ [{
      formal
      selection := {type := b,subtype := some target.subtype,term := .reference formal}
      actual := .expression {type := a,subtype := some source.subtype,term := .reference localId}
      origin := localDecl.origin}]
  for formal in formals do
    if !result.any (·.formal == formal) then
      let source ← getObject formal
      let actual ← if let some value := source.initial then pure (Actual.default_ value)
        else if kind == .generic_ || source.mode == .in_ then fail (← declaration formal).origin .invalidBinding "entity formal has no component association or default"
        else pure .open_
      result := result ++ [{formal,selection := {type := (library.subtypes[source.subtype.index]!).base,subtype := some source.subtype,term := .reference formal},actual,origin := (← declaration formal).origin}]
  return result

/-- Choose a stable hierarchy path segment for a concurrent statement. -/
private def segment (statement : Statement) (position : Nat) : Build String := do
  if let some label := statement.label then return (← declaration label).name.spelling
  return s!"$concurrent{position}"

/-- Test the instance label before resolving precedence among binding rules. -/
private def selectionMatches (selection : InstantiationSelection) (label : Option DeclId) : Bool :=
  match selection with | .all | .others => true | .labels labels => label.any labels.contains

/-- Resolve applicable binding rules, giving explicit matches precedence over others. -/
private def ruleFor (owner : InstanceId) (scope : ScopeId) (component : DeclId) (label : Option DeclId)
    (rules : List BindingRule) : Build (Option BindingRule) := do
  let design ← get
  let mut applicable := []
  for rule in rules do
    if rule.scope == scope && rule.component == component && selectionMatches rule.selection label &&
        configurationAncestorsMatch design owner rule.ancestors then
      if ← configurationBlocksMatch design owner rule.blocks then applicable := applicable ++ [rule]
  let explicit := applicable.filter (fun rule => rule.selection != .others)
  if explicit.length > 1 then fail {} .invalidBinding "component instance has overlapping configuration bindings"
  if let some rule := explicit.head? then return some rule
  if applicable.length > 1 then fail {} .invalidBinding "component instance has multiple others bindings"
  return applicable.head?

/-- Apply incremental associations while preserving already connected ports. -/
private def mergeMap (primary additional : List Association) (ports : Bool) (origin : Origin) : Build (List Association) := do
  let mut result := primary
  for formal in (additional.map (·.formal)).eraseDups do
    if ports && (primary.filter (·.formal == formal)).any (fun a => !a.wasOpen && a.actual != .open_) then
      fail origin .invalidBinding "incremental binding cannot replace a non-open port association"
    result := result.filter (·.formal != formal) ++ additional.filter (·.formal == formal)
  return result

/-- Combine local and configuration bindings for a single component instance. -/
private def componentBinding (owner : InstanceId) (reference : SourceRef) (component : DeclId) (label : Option DeclId) : Build (Option BindingRule) := do
  let design ← get
  let localRule ← ruleFor owner reference.scope component label design.program.bindingRules
  let configurationRules := (design.instances[owner.index]!).configuration.bind (fun id => design.program.configurations.find? (·.declaration == id)) |>.map (·.rules) |>.getD []
  let some configured ← ruleFor owner reference.scope component label configurationRules | return localRule
  if let some primary := localRule then
    if let some target := primary.target then
      if configured.explicitOpen || configured.target.any (· != target) then fail configured.origin .invalidBinding "incremental entity aspect must preserve its primary binding"
  let target ← if let some target := configured.target.orElse (fun _ => localRule.bind (·.target)) then pure (some target)
    else if configured.explicitOpen || localRule.any (·.explicitOpen) then pure none
    else pure ((← defaultEntity component).map (fun entity => Target.entity entity none))
  if target.isNone then return some {configured with explicitOpen := true}
  let some target := target | fail configured.origin .invalidCore "binding target is missing"
  let entity ← match target with
    | .entity id _ => pure id
    | .configuration id =>
      let some cfg := design.program.configurations.find? (·.declaration == id) | fail configured.origin .invalidCore "binding configuration is missing"
      pure cfg.entity
    | .component _ => fail configured.origin .invalidCore "invalid binding target"
  let incremental := configured.incremental || localRule.any (fun r => !r.explicitOpen)
  let generics ← if incremental then do
      let base ← if let some values := localRule.bind (·.generics) then pure values else defaultMap component entity .generic_
      if let some values := configured.generics then pure (some (← mergeMap base values false configured.origin)) else pure (some base)
    else pure (configured.generics.orElse (fun _ => localRule.bind (·.generics)))
  let ports ← if incremental then do
      let base ← if let some values := localRule.bind (·.ports) then pure values else defaultMap component entity .port
      if let some values := configured.ports then pure (some (← mergeMap base values true configured.origin)) else pure (some base)
    else pure (configured.ports.orElse (fun _ => localRule.bind (·.ports)))
  return some {configured with target := some target,generics,ports,explicitOpen := false}

/-- Resolve the selected entity and architecture before entering the component. -/
private def componentTarget (template : InstanceTemplate) (binding : Target) (origin : Origin) : Build (DeclId × Option DeclId × Option DeclId) := do
  let (entity,architecture,configuration) ← match binding with
    | .entity entity architecture => pure (entity,architecture,none)
    | .configuration id =>
      let some cfg := (← get).program.configurations.find? (·.declaration == id) | fail origin .invalidBinding "binding configuration does not exist"
      pure (cfg.entity,some cfg.architecture,some id)
    | .component _ => fail origin .invalidBinding "binding indication cannot select a component"
  let (entity, architecture) ← if let some binding := template.specialized then do
    unless entity == binding.original do
      fail origin .invalidBinding "no checked specialization for the configured entity"
    let specialized := binding.entity
    let env ← library
    let selected ← architecture.mapM fun arch => do
      let name := env.names.declarations[arch.index]!.name.key
      let some clone := env.index.units.find? (fun unit => unit.primary == some specialized &&
          env.names.declarations[unit.declaration.index]!.name.key == name)
        | fail origin .invalidBinding "missing specialized architecture"
      pure clone.declaration
    pure (specialized, selected)
  else pure (entity, architecture)
  return (entity, architecture, configuration)

mutual

/-- Start a fresh entity scope and elaborate its selected architecture. -/
private partial def entityInstance (parent : Option InstanceId) (caller : Option InstanceId) (path : String)
    (entity : DeclId) (explicit : Option DeclId) (generics ports : List Association) (source : Option SourceRef)
    (depth : Nat) (configuration : Option DeclId := none) : Build InstanceId := do
  if depth == 0 then fail {} .recursiveHierarchy "hierarchy depth resource bound exceeded"
  if (← get).program.behavior.library.index.templates.contains entity then
    fail (← unit entity).origin .invalidBinding "entity requires nonobject generic actuals"
  let architecture ← latestArchitecture entity explicit
  let entityUnit ← unit entity
  let architectureUnit ← unit architecture
  let id ← newInstance {kind := .entity entity architecture,parent,lexicalParent := none,scopes := [entityUnit.scope,architectureUnit.scope],path,source,configuration}
  if parent.isNone then
    libraryPackages id
    if let some (scope, _) := (← library).index.rootSite then checkPackageMaps id scope
  let caller := caller.getD id
  newInterface id entityUnit.scope caller .generic_ generics parent.isNone
  newInterface id entityUnit.scope caller .port ports parent.isNone
  locals id entityUnit.scope
  locals id architectureUnit.scope
  expandRegion id entityUnit.scope depth
  expandRegion id architectureUnit.scope depth
  return id

/-- Create the component interface only when a binding supplies an entity. -/
private partial def expandComponent (owner : InstanceId) (statement : Statement)
    (reference : SourceRef) (path : String) (depth : Nat)
    (template : InstanceTemplate) (component : DeclId) : Build Unit := do
  let concrete := template.specialized.map (·.component) |>.getD component
  let source ← declaration concrete
  let some scope := source.memberScope | fail statement.origin .invalidCore "component interface is absent"
  let rule ← componentBinding owner reference component statement.label
  let binding ← if rule.any (·.explicitOpen) then pure none
    else if let some target := rule.bind (·.target) then pure (some target)
    else pure ((← defaultEntity component).map (fun entity => Target.entity entity none))
  let kind := if binding.isSome then InstanceKind.component component else .unbound component
  -- §14.5.4. Keep a source marker for hierarchy checks and netlist diagnostics.
  -- An unbound statement creates no interface and evaluates no actuals.
  let scopes := if binding.isSome then [scope] else []
  let id ← newInstance {
    kind, parent := some owner, lexicalParent := some owner, scopes, path, source := some reference }
  let some binding := binding | return
  newInterface id scope owner .generic_ template.generics
  newInterface id scope owner .port template.ports
  let configured := rule.bind fun r => template.configured.lookup r.origin
  let template := {template with specialized := configured <|> template.specialized}
  let (entity, architecture, configuration) ← componentTarget template binding statement.origin
  let genericMap := (template.specialized.bind (·.generics)).orElse fun _ => rule.bind (·.generics)
  let portMap := (template.specialized.bind (·.ports)).orElse fun _ => rule.bind (·.ports)
  let generics ← if let some map := genericMap then pure map
    else defaultMap concrete entity .generic_
  let ports ← if let some map := portMap then pure map
    else defaultMap concrete entity .port
  let _ ← entityInstance (some id) (some id) (path ++ ".$entity") entity architecture generics ports none (depth-1) configuration
  pure ()

/-- Instantiate every iteration or the selected conditional alternative. -/
private partial def expandGenerate (owner : InstanceId) (statement : Statement)
    (reference : SourceRef) (path : String) (depth : Nat) : Build Unit := do
  match statement.node with
  | .forGenerate scope parameter range =>
    let bounds ← evaluateBounds (← get) owner range
    let some length := bounds.length | fail statement.origin .invalidLiteral "generate bounds are not discrete"
    if length > (← get).limits.maxInstances then fail statement.origin .recursiveHierarchy "generate exceeds instance resource bound"
    let some first := rank? bounds.left | fail statement.origin .invalidLiteral "generate bounds are not discrete"
    for offset in [:length] do
      let index := if bounds.direction == .to then first+(offset : Int) else first-(offset : Int)
      let value := match bounds.left with | .enumeration _ => Value.enumeration index.toNat | _ => .number (Rat.ofInt index)
      let id ← newInstance {kind := .generate,parent := some owner,lexicalParent := some owner,scopes := [scope],path := path ++ s!"({index})",source := some reference,generateValue := some value}
      let source ← getObject parameter
      let subtype ← specialize (← get) owner source.subtype
      let _ ← addObject id parameter subtype (some value)
      locals id scope
      expandRegion id scope (depth-1)
  | .ifGenerate alternatives =>
    for alternative in alternatives do
      let selected ← if let some condition := alternative.condition then
        pure ((← evaluate (← get) owner condition) == .enumeration 1) else pure true
      if selected then
        generateRegion owner alternative.scope path reference depth
        break
  | .caseGenerate selector alternatives =>
    let value ← evaluate (← get) owner selector
    let mut chosen := none
    let mut otherwise := none
    for alternative in alternatives do
      for choice in alternative.choices do
        if choice == .others then otherwise := some alternative.scope
        else if ← choiceMatches owner value choice then chosen := some alternative.scope
    let some scope := chosen.orElse (fun _ => otherwise) | fail statement.origin .invalidLiteral "case generate has no matching alternative"
    generateRegion owner scope path reference depth
  | _ => fail statement.origin .invalidCore "expected a generate statement"

/-- Instantiate concurrent statements in source order within a bounded hierarchy. -/
private partial def expandRegion (owner : InstanceId) (scope : ScopeId) (depth : Nat) : Build Unit := do
  let some region := (← get).program.regions.find? (·.scope == scope) | return
  for (statement,position) in region.statements.zipIdx do
    let reference : SourceRef := {scope,position}
    let path := (← get).instances[owner.index]!.path ++ "." ++ (← segment statement position)
    match statement.node with
    | .process_ scope =>
      let some body := (← get).program.behavior.bodies.find? (·.scope == scope) | fail statement.origin .invalidCore "process body was not analyzed"
      let .process_ postponed sensitivity := body.owner | fail statement.origin .invalidCore "process body owner mismatch"
      let id ← newInstance {kind := .process_,parent := some owner,lexicalParent := some owner,scopes := [scope],path,source := some reference}
      locals id scope
      let _ ← addProcess {owner := id,code := .body scope,postponed,sensitivity}
      pure ()
    | .equivalent code postponed guard =>
      let _ ← addProcess {
        owner, statementPath := some path, statementLabel := statement.label
        code := .equivalent code guard, postponed
        sensitivity := equivalentSensitivity (← library) code guard }
      pure ()
    | .instance template =>
      match template.target with
      | .entity entity architecture =>
        let _ ← entityInstance (some owner) (some owner) path entity architecture template.generics template.ports (some reference) (depth-1)
        pure ()
      | .configuration configuration =>
        let some cfg := (← get).program.configurations.find? (·.declaration == configuration) | fail statement.origin .invalidBinding "configuration does not exist"
        let _ ← entityInstance (some owner) (some owner) path cfg.entity (some cfg.architecture) template.generics template.ports (some reference) (depth-1) (some configuration)
        pure ()
      | .component component =>
        expandComponent owner statement reference path depth template component
    | .block_ scope generics ports guard =>
      let id ← newInstance {kind := .block_,parent := some owner,lexicalParent := some owner,scopes := [scope],path,source := some reference,guard}
      newInterface id scope owner .generic_ generics
      newInterface id scope owner .port ports
      locals id scope
      expandRegion id scope (depth-1)
    | .forGenerate .. | .ifGenerate .. | .caseGenerate .. =>
      expandGenerate owner statement reference path depth

/-- Elaborate the declarations and statements of an active generate alternative. -/
private partial def generateRegion (owner : InstanceId) (scope : ScopeId) (path : String) (source : SourceRef) (depth : Nat) : Build Unit := do
  let id ← newInstance {kind := .generate,parent := some owner,lexicalParent := some owner,scopes := [scope],path,source := some source}
  locals id scope
  expandRegion id scope (depth-1)

/-- Test a case-generate choice using the elaborated direction of discrete ranges. -/
private partial def choiceMatches (owner : InstanceId) (value : Value) (choice : Choice) : Build Bool := do
  match choice with
  | .others => return true
  | .value expression => return (← evaluate (← get) owner expression) == value
  | .range range =>
    let bounds ← evaluateBounds (← get) owner range
    let some a := rank? bounds.left | return false
    let some b := rank? bounds.right | return false
    let some n := rank? value | return false
    return if bounds.direction == .to then a ≤ n && n ≤ b else b ≤ n && n ≤ a
  | _ => return false
end

/-- Hierarchy construction; driver discovery and independent validation follow. -/
def elaborateHierarchyUntil (program : Program) (top : Top) (limits : Limits)
    (cutoff : Option Nat) : Initializing Design := do
  let library := program.behavior.library
  let some logical := library.index.libraries.find? (·.name.key == (Identifier.ofSpelling top.library).key) | errorAt {} .unknownLibrary "top library does not exist"
  let selected := library.index.units.find? (fun unit => [Units.Kind.entity,.configuration].contains unit.kind && unit.library == logical.declaration &&
    (library.names.declarations[unit.declaration.index]!).name.key == (Names.Designator.identifier (Identifier.ofSpelling top.entity)).key)
  let some selected := selected | errorAt {} .unresolvedName "top entity/configuration does not exist"
  let cfg := program.configurations.find? (·.declaration == selected.declaration)
  let entityId := cfg.map (·.entity) |>.getD selected.declaration
  let some entity := library.index.units.find? (·.declaration == entityId) | errorAt {} .invalidCore "configuration entity is absent"
  let explicit ← top.architecture.mapM fun name => do
    let some unit := library.index.units.find? (fun unit => unit.kind == .architecture && unit.primary == some entity.declaration &&
      (library.names.declarations[unit.declaration.index]!).name.key == (Names.Designator.identifier (.basic name)).key) | errorAt {} .unresolvedName "top architecture does not exist"
    return unit.declaration
  let mut generics := []
  for (name,value) in top.generics do
    let some formal := (interface library entity.scope .generic_).find? (fun id => (library.names.declarations[id.index]!).name.key == (Names.Designator.identifier (.basic name)).key)
      | errorAt {} .invalidPortMap "top generic does not exist"
    if generics.any (·.formal == formal) then errorAt {} .duplicate "duplicate top generic override"
    let .object source ← Behavior.binding library formal | errorAt {} .invalidCore "top generic has no binding"
    let type := (library.subtypes[source.subtype.index]!).base
    if !valueHasType library 1024 type value then errorAt {} .typeMismatch "top generic value has a different type"
    generics := generics ++ [{formal,selection := {type,term := .reference formal,subtype := some source.subtype},actual := .expression {type,term := .literal value},origin := {}}]
  if cfg.isSome && top.architecture.isSome then errorAt {} .invalidBinding "a top configuration determines its architecture"
  let explicit := (cfg.map (·.architecture)).orElse (fun _ => explicit)
  let (_,design) ← (entityInstance none none top.entity entity.declaration explicit generics [] none limits.maxDepth (cfg.map (·.declaration))).run {
    program, top, limits, root := ⟨0⟩, initialFiles := limits.fileInputs.map FileStore.start} cutoff
  let design ← bindStatements design
  return {design with disconnectDelays := ← disconnectionDelays design}

/-- Construct the entire hierarchy for reuse with different simulation settings. -/
def elaborateHierarchy (program : Program) (top : Top) (limits : Limits := {}) : Result Design :=
  Initializing.complete (elaborateHierarchyUntil program top limits none)

end LeanVHDL.ResolvedCore.Semantic.Concurrent
