/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Files

/-!
# Object initialization and protected method binding

A process retains its variables across suspensions. A subprogram creates a
fresh frame at each call. A protected object instead keeps its private
declarations in a frame indexed by receiver identity. Methods access that
frame directly, including nested calls through private helpers.
-/

namespace LeanVHDL.Simulation.Compiler

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Recover a handle captured on entry to a call, including recursive calls. -/
def frameHandle (id : DeclId) (site : Origin) : Handle := fun locals => do
  let some operand := locals.lookup id | errorAt site .invalidCore "unbound resource"
  let .pointer key := operand.value | errorAt site .invalidCore "invalid resource handle"
  return key

/-- Bind private declarations to the selected receiver. Unqualified calls
inside a method inherit the bindings already in scope. -/
def methodContext (ctx : Context) (receiver : Option DeclId) (site : Origin) : Result Context := do
  let some id := receiver | return ctx
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let .object obj ← Behavior.binding library id | errorAt site .invalidCore "invalid receiver"
  let type := library.subtypes[obj.subtype.index]!.base
  let .protected_ _ scope := library.types[type.index]!.shape
    | errorAt site .typeMismatch "expected a protected receiver"
  let handle ← ctx.handle id site
  let mut nested := ctx
  for member in library.names.scopes[scope.index]!.declarations do
    let some (.object field) := library.bindings[member.index]?.join | continue
    let subtype ← Concurrent.specialize design ctx.owner field.subtype
    if field.class_ == .file || library.types[subtype.type.template.index]!.shape matches .protected_ .. then
      let child : Handle := fun locals => do
        let key ← handle locals
        let fields := (← get).storage.members.getD key []
        frameHandle member site fields
      nested := {nested with handles := (member, child) :: nested.handles}
    else
      nested := {nested with
        receivers := (member, handle) :: nested.receivers
        objects := (member, subtype) :: nested.objects}
  return nested

/-- Evaluate bounds before the initializer, checking the result against the
concrete subtype, including the actual bounds of an open array constant. -/
private def localReader (compile : CompileOperand) (ctx : Context) (obj : Object) (site : Origin) :
    Compile (Concurrent.SubtypeInstance × ReadOperand) := do
  let (template, bounds) ← compileSubtype (contents compile) ctx obj.subtype
  let init ← obj.initial.mapM (compile ctx)
  return (template, fun snapshot locals => do
    let subtype ← bounds snapshot locals
    let value ← if let some load := init then load snapshot locals else do
      let some value ← Concurrent.initialDefault ctx.kernel.design ctx.owner subtype
        | errorAt site .typeMismatch "local object requires definite bounds or an initializer"
      pure ({value, indices := subtype.indices} : Operand)
    let concrete ← withBounds subtype value.indices site
    checkValue ctx concrete site value.value
    return {value with indices := concrete.indices})

/-- Construct the private declarations of one protected object, or open a
file. The supplied key belongs to the elaborated object or the current call. -/
abbrev InitializeObject := Nat → Snapshot → Locals → Runtime Unit

/-- Run declaration initializers in lexical order, extending the frame after
each one so later initializers see exactly the objects already created. -/
private def enterDeclarations (readers : Array (DeclId × ReadOperand)) (snapshot : Snapshot)
    (caller : Locals) : Runtime Locals := do
  let mut locals := caller
  for (key, load) in readers do
    let value ← load snapshot locals
    locals := (key, value) :: (← flushLocals locals)
  return locals

/-- Keep only declarations belonging to the receiver. The enclosing
frame is visible to initializers but remains owned by the caller. -/
private def initializeMembers (enter : Snapshot → Locals → Runtime Locals) : InitializeObject :=
  fun key snapshot locals => do
    let values ← enter snapshot locals
    let fields := values.take (values.length - locals.length)
    modify fun state => {state with storage.members := state.storage.members.insert key fields}

/-- A named array constraint has a slot in each activation. A recursive
call hides the caller's slot before computing its own range. -/
private def namedArray (compile : CompileOperand) (ctx : Context) (id : DeclId)
    (sid : SubtypeId) : Compile (Context × ReadOperand) := do
  let fresh := {ctx with localBounds := ctx.localBounds.filter (·.1 != sid)}
  let (_, load) ← compileSubtype (contents compile) fresh sid
  let save : ReadOperand := fun snapshot locals => do
    let subtype ← load snapshot locals
    return {value := .array [], indices := subtype.indices}
  return ({fresh with localBounds := (sid, id) :: fresh.localBounds}, save)

/-- Compile a declaration region once. The returned function creates fresh
objects each time the region is entered. -/
def declarations (compile : CompileOperand) (ctx : Context) :
    Nat → ScopeId → Compile (Context × (Snapshot → Locals → Runtime Locals))
  | 0, _ => errorAt {} .invalidBinding "recursive protected object declaration"
  | fuel + 1, scope => do
    let library := ctx.kernel.design.program.behavior.library
    let mut nested := ctx
    let mut readers := #[]
    for id in library.names.scopes[scope.index]!.declarations do
      let binding := library.bindings[id.index]?.join
      if let some (.subtype sid) := binding then
        if let .array ranges := library.subtypes[sid.index]!.constraint then
          if ranges.all Option.isSome then
            let (next, save) ← namedArray compile nested id sid
            nested := next
            readers := readers.push (id, save)
        continue
      let some (.object obj) := binding | continue
      if obj.class_ == .parameter then continue
      let site := library.names.declarations[id.index]!.origin
      let type := library.subtypes[obj.subtype.index]!.base
      let shape := library.types[type.index]!.shape
      if obj.class_ == .file || shape matches .protected_ .. then
        let setup : InitializeObject ← match shape with
          | .protected_ _ body => do
            let (_, enter) ← declarations compile nested fuel body
            pure (initializeMembers enter)
          | _ => fileInitializer (contents compile) nested obj.opening
        let load : ReadOperand := fun snapshot locals => do
          let key ← freshAddress
          setup key snapshot locals
          return {value := .pointer key, owned := true}
        readers := readers.push (id, load)
        nested := {nested with handles := (id, frameHandle id site) :: nested.handles}
      else
        let (subtype, load) ← localReader compile nested obj site
        readers := readers.push (id, load)
        nested := {nested with objects := (id, subtype) :: nested.objects}
    return (nested, enterDeclarations readers)

/-- Give each nested receiver a fresh runtime handle while preserving
private values and their access addresses from the checked design. -/
private def restoreReceiver (design : Concurrent.Design) :
    Nat → Concurrent.Receiver → ScopeId → Nat → Runtime Unit
  | 0, _, _, _ => errorAt {} .invalidCore "excessive protected nesting"
  | fuel + 1, receiver, scope, key => do
    let library := design.program.behavior.library
    let some fields := design.initialMembers.get? receiver
      | errorAt {} .invalidCore "missing protected receiver"
    let mut locals : Locals := fields.map fun (id, field) =>
      (id, {value := field.value, indices := field.subtype.indices})
    for id in library.names.scopes[scope.index]!.declarations do
      let some (.object obj) := library.bindings[id.index]?.join | continue
      if let some handle := design.privateFiles.get? (receiver.child id) then
        locals := (id, {value := .pointer handle, owned := true}) :: locals
        continue
      let base := library.subtypes[obj.subtype.index]!.base
      let .protected_ _ body := library.types[base.index]!.shape | continue
      let handle ← freshAddress
      restoreReceiver design fuel (receiver.child id) body handle
      locals := (id, {value := .pointer handle, owned := true}) :: locals
    modify fun state => {state with storage.members := state.storage.members.insert key locals}

/-- Restore an elaborated protected object or set up a resource whose
initialization requires the external files supplied for this run. -/
def staticObject (compile : CompileOperand) (ctx : Context) (obj : Object)
    (id : ObjectId) : Compile InitializeObject := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let type := library.subtypes[obj.subtype.index]!.base
  if let .protected_ _ scope := library.types[type.index]!.shape then
    let receiver : Concurrent.Receiver := {root := id.index}
    if design.initialMembers.contains receiver then
      return fun key _ _ => restoreReceiver design design.limits.maxDepth receiver scope key
    let (_, enter) ← declarations compile ctx 64 scope
    return initializeMembers enter
  fileInitializer (contents compile) ctx obj.opening

end LeanVHDL.Simulation.Compiler
