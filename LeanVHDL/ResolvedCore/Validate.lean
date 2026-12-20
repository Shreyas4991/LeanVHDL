/-
Copyright (c) 2026 CircleanN Authors.
Authors: CircleanN Authors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Resolve

/-!
Independent validation of the scalar core. It checks references, expression and
statement types, scope ownership, hierarchy, port aliases, and driver ownership.
Validation is executable and total; recursive checks have an explicit depth bound.
A `CheckedDesign` carries evidence that this validator accepted its data. This is
not yet a theorem of correspondence with the VHDL language standard.
-/
namespace LeanVHDL.ResolvedCore

private def require (condition : Bool) (message : String) (origin : Origin := {}) : Result Unit :=
  if condition then .ok () else errorAt origin .invalidCore message

private def getRef (table : Array α) (id : Id kind) (name : String) : Result α :=
  match table[id.index]? with
  | some entry => .ok entry
  | none => errorAt {} .invalidCore s!"invalid {name} reference {id.index}"

private def checkOrigin (d : Design) (origin : Origin) : Result Unit := do
  require (origin.source < d.sources.size) "source reference is out of bounds" origin
  if let some span := origin.span then
    require (span.start ≤ span.stop && span.stop ≤ d.sources[origin.source]!.tree.source.utf8ByteSize)
      "source span is out of bounds" origin

/-- Follow direct port connections; a cycle or invalid reference is an error. -/
def canonicalObject (d : Design) (id : ObjectId) : Result ObjectId :=
  let rec follow : Nat → ObjectId → Result ObjectId
    | 0, _ => errorAt {} .invalidCore "cyclic port aliases"
    | n+1, id => do
      let object ← getRef d.objects id "object"
      match object.aliasOf with
      | none => pure id
      | some next => follow n next
  follow (d.objects.size + 1) id

private def objectType (d : Design) (id : ObjectId) : Result TypeId := do
  let object ← getRef d.objects id "object"
  return (← getRef d.subtypes object.subtype "subtype").base

private def accessible (d : Design) (owner : InstanceId) (locals : List ObjectId) (id : ObjectId) : Bool :=
  (d.objects[id.index]?).any fun object =>
    object.owner == owner && (isSignal object || locals.contains id ||
      (object.kind == .constant && !(d.processes.toList.any (fun p => p.locals.contains id))))

private def checkExpr (d : Design) (owner : InstanceId) (locals : List ObjectId) : Nat → Expr → Result Unit
  | 0, expr => errorAt expr.origin .invalidCore "expression exceeds validation depth limit"
  | fuel+1, expr => do
    checkOrigin d expr.origin
    let _ ← getRef d.types expr.type "type"
    match expr.term with
    | .literal value => require (valueHasType d.types value expr.type) "literal/type mismatch" expr.origin
    | .read id =>
      require (accessible d owner locals id) "object read is outside its scope" expr.origin
      require ((← objectType d id) == expr.type) "object read/type mismatch" expr.origin
    | .attribute id attr =>
      let object ← getRef d.objects id "object"
      require (accessible d owner locals id && isSignal object) "attribute needs a visible signal" expr.origin
      let expected ← if attr == .event then pure Standard.boolean else objectType d id
      require (expr.type == expected) "signal attribute/type mismatch" expr.origin
    | .call id arguments =>
      let signature ← getRef d.subprograms id "subprogram"
      require (signature.result == expr.type && signature.parameters.length == arguments.length)
        "call signature mismatch" expr.origin
      for (parameter, argument) in signature.parameters.zip arguments do
        checkExpr d owner locals fuel argument
        require (parameter.type == argument.type) "call argument/type mismatch" argument.origin
        if parameter.class_ == .signal then
          let .read id := argument.term | errorAt argument.origin .invalidCore "signal parameter needs a signal name"
          require ((← getRef d.objects id "object") |> isSignal) "signal parameter has a non-signal actual" argument.origin
    | .index _ _ => errorAt expr.origin .invalidCore "indexed expressions are outside the validated scalar core"

private def checkTime (d : Design) (owner : InstanceId) (locals : List ObjectId) (expr : Expr) : Result Unit := do
  checkExpr d owner locals 1024 expr
  require (expr.type == Standard.time) "delay expression is not TIME" expr.origin
  if let some (.time delay) := staticValue? d expr then
    require (delay ≥ 0) "negative delay" expr.origin

private def checkStmt (d : Design) (pid : ProcessId) (process : Process) : Nat → Stmt → Result Unit
  | 0, _ => errorAt process.origin .invalidCore "statement exceeds validation depth limit"
  | fuel+1, statement => do
    match statement with
    | .null_ => pure ()
    | .branch condition yes no =>
      checkExpr d process.owner process.locals 1024 condition
      require (condition.type == Standard.boolean) "branch condition is not BOOLEAN" condition.origin
      for child in yes ++ no do checkStmt d pid process fuel child
    | .variableWrite id value =>
      let object ← getRef d.objects id "object"
      require (object.kind == .variable && process.locals.contains id) "variable write outside process scope" value.origin
      checkExpr d process.owner process.locals 1024 value
      require ((← objectType d id) == value.type) "variable assignment/type mismatch" value.origin
    | .schedule id waveform mechanism =>
      let driver ← getRef d.drivers id "driver"
      let target ← getRef d.objects driver.target "object"
      require (driver.owner == pid && target.owner == process.owner && writableSignal target)
        "assignment does not use an owned writable driver" driver.origin
      let type ← objectType d driver.target
      require (!waveform.isEmpty) "empty waveform" driver.origin
      let mut previous : Option Int := none
      for element in waveform do
        checkExpr d process.owner process.locals 1024 element.value
        require (element.value.type == type) "waveform value/type mismatch" element.value.origin
        checkTime d process.owner process.locals element.after
        if let some (.time delay) := staticValue? d element.after then
          require (!(previous.any (· ≥ delay))) "waveform delays are not strictly increasing" element.after.origin
          previous := some delay
        else previous := none
      if let .inertial (some rejection) := mechanism then
        checkTime d process.owner process.locals rejection
        if let some (.time reject) := staticValue? d rejection then
          if let some first := waveform.head? then
            if let some (.time delay) := staticValue? d first.after then
              require (reject ≤ delay) "rejection exceeds first waveform delay" rejection.origin

private def usedDrivers : Nat → Stmt → List DriverId
  | 0, _ => []
  | n+1, .branch _ yes no => (yes ++ no).flatMap (usedDrivers n)
  | _, .schedule id _ _ => [id]
  | _, _ => []

/-- Check the supported core independently of its CST elaborator. -/
def validate (d : Design) : Result Unit := do
  -- Builtin signatures are part of the trusted initial environment, not user data.
  require (d.types == Standard.types && d.subprograms == Standard.subprograms && d.packages == Standard.packages)
    "standard environment was altered"
  let _ ← getRef d.instances d.root "root instance"
  require (d.instances[d.root.index]!.parent.isNone) "root has a parent"
  for subtype in d.subtypes do
    let type ← getRef d.types subtype.base "subtype base"
    match subtype.constraint with
    | .unconstrained => pure ()
    | .scalarRange _ _ _ => require (type.definition == .integer || type.definition == .time) "invalid scalar constraint"
    | .indexRange _ _ _ => errorAt {} .invalidCore "array constraints are outside the scalar core"
    if let some resolution := subtype.resolution then
      require (subtype.base == Standard.logic && resolution == Standard.resolved) "unsupported resolution function"
  for index in [:d.instances.size] do
    let inst := d.instances[index]!
    let id : InstanceId := ⟨index⟩
    checkOrigin d inst.origin
    require (inst.objects.eraseDups == inst.objects && inst.ports.eraseDups == inst.ports &&
      inst.children.eraseDups == inst.children && inst.processes.eraseDups == inst.processes)
      "duplicate instance table members" inst.origin
    if id != d.root then
      let some parent := inst.parent | errorAt inst.origin .invalidCore "non-root instance has no parent"
      require ((← getRef d.instances parent "parent").children.contains id) "parent/child mismatch" inst.origin
      -- Elaborated hierarchy is in preorder, so parents strictly precede children.
      require (parent.index < index) "hierarchy is not an acyclic preorder" inst.origin
    for child in inst.children do
      require ((← getRef d.instances child "child").parent == some id) "child/parent mismatch" inst.origin
    for object in inst.objects do
      require ((← getRef d.objects object "object").owner == id) "instance/object ownership mismatch" inst.origin
    for port in inst.ports do
      require (inst.objects.contains port) "port absent from instance objects" inst.origin
      let object ← getRef d.objects port "port"
      let .port _ := object.kind | errorAt object.origin .invalidCore "non-port in port list"
    for pid in inst.processes do
      require ((← getRef d.processes pid "process").owner == id) "instance/process ownership mismatch" inst.origin
    require ((inst.bindings.map (·.formal)).eraseDups.length == inst.bindings.length) "duplicate port bindings" inst.origin
    if inst.parent.isSome then require (inst.bindings.map (·.formal) == inst.ports) "incomplete port bindings" inst.origin
    else require inst.bindings.isEmpty "root has port bindings" inst.origin
    for binding in inst.bindings do
      require (inst.ports.contains binding.formal) "binding formal is not an instance port" inst.origin
      let formal ← getRef d.objects binding.formal "formal"
      let .port mode := formal.kind | errorAt formal.origin .invalidCore "formal is not a port"
      match binding.actual with
      | .open_ =>
        require (mode != .in_ && formal.aliasOf.isNone) "invalid open port" formal.origin
      | .expression expr =>
        let some parent := inst.parent | errorAt inst.origin .invalidCore "bound instance has no parent"
        -- Static defaults may have origins in the child source; they contain no reads.
        checkExpr d parent [] 1024 expr
        require (expr.type == (← objectType d binding.formal)) "port binding/type mismatch" expr.origin
        let expectedAlias ← match expr.term with
          | .read id => do
            let actual ← getRef d.objects id "actual"
            if mode != .in_ then require (writableSignal actual) "output actual is not writable" expr.origin
            pure (if isSignal actual then some id else none)
          | _ => do
            require (mode == .in_) "output actual is not a signal name" expr.origin
            pure none
        require (formal.aliasOf == expectedAlias) "binding/alias mismatch" formal.origin
  for index in [:d.objects.size] do
    let object := d.objects[index]!
    let id : ObjectId := ⟨index⟩
    checkOrigin d object.origin
    let owner ← getRef d.instances object.owner "object owner"
    require (owner.objects.contains id) "object missing from its owner" object.origin
    let subtype ← getRef d.subtypes object.subtype "object subtype"
    if object.kind == .constant then require object.initial.isSome "constant has no value" object.origin
    if object.kind == .variable then
      require (d.processes.toList.any (fun p => p.locals.contains id)) "variable has no process scope" object.origin
    if let some initial := object.initial then
      require (valueInSubtype d.types subtype initial) "initial value/subtype mismatch" object.origin
    let .port _ := object.kind
      | do
        require object.aliasOf.isNone "non-port object has an alias" object.origin
        continue
    require (owner.ports.contains id) "port missing from owner port list" object.origin
    if let some alias := object.aliasOf then
      let actual ← getRef d.objects alias "alias"
      require (owner.parent == some actual.owner && isSignal actual) "alias must refer to a parent signal" object.origin
      require ((← objectType d alias) == subtype.base) "port alias/type mismatch" object.origin
    let _ ← canonicalObject d id
  for index in [:d.processes.size] do
    let process := d.processes[index]!
    let id : ProcessId := ⟨index⟩
    checkOrigin d process.origin
    require ((← getRef d.instances process.owner "process owner").processes.contains id)
      "process missing from owner" process.origin
    require (process.locals.eraseDups == process.locals && process.sensitivity.eraseDups == process.sensitivity)
      "duplicate process locals/sensitivity" process.origin
    for localId in process.locals do
      let object ← getRef d.objects localId "local"
      require (object.owner == process.owner && (object.kind == .variable || object.kind == .constant))
        "invalid process-local object" object.origin
      require ((d.processes.toList.filter (fun p => p.locals.contains localId)).length == 1)
        "local object is shared between processes" object.origin
    for signal in process.sensitivity do
      require (accessible d process.owner process.locals signal && isSignal (← getRef d.objects signal "sensitivity"))
        "invalid sensitivity item" process.origin
    for statement in process.body do checkStmt d id process 1024 statement
  for index in [:d.drivers.size] do
    let driver := d.drivers[index]!
    let id : DriverId := ⟨index⟩
    checkOrigin d driver.origin
    let process ← getRef d.processes driver.owner "driver owner"
    let target ← getRef d.objects driver.target "driver target"
    require (target.owner == process.owner && writableSignal target) "invalid driver target" driver.origin
    require ((process.body.flatMap (usedDrivers 1024)).contains id) "unused driver" driver.origin
    require ((d.drivers.toList.filter (fun other => other.owner == driver.owner && other.target == driver.target)).length == 1)
      "duplicate process/target driver" driver.origin
    let net ← canonicalObject d driver.target
    let netObject ← getRef d.objects net "net"
    let subtype ← getRef d.subtypes netObject.subtype "net subtype"
    if subtype.resolution.isNone then
      let mut sourceCount := 0
      for other in d.drivers do
        if (← canonicalObject d other.target) == net then sourceCount := sourceCount + 1
      if sourceCount > 1 then
        errorAt driver.origin .invalidDriver "multiple drivers on an unresolved net"
  return ()

/-- Evidence of acceptance by the executable invariant checker. -/
def WellFormed (design : Design) : Prop := validate design = .ok ()

structure CheckedDesign where
  design : Design
  wellFormed : WellFormed design

/-- The equality witness is obtained by inspecting the actual validator result. -/
def check (design : Design) : Result CheckedDesign :=
  match h : validate design with
  | .ok () => .ok ⟨design, h⟩
  | .error diagnostics => .error diagnostics

end LeanVHDL.ResolvedCore
