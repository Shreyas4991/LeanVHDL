/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Selections
import LeanVHDL.Simulation.History

/-!
# Binding process objects and subprogram parameters

A compiled process addresses signals by history slot and local objects by
declaration. Calls share signal identities with the caller. Value parameters
and local declarations get a new binding on each invocation, with variable
outputs copied back when the procedure returns.
-/

namespace LeanVHDL.Simulation.Compiler

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Static bindings visible while compiling one process or subprogram. -/
structure Context where
  /-- Shared routing and elaborated design containing the process. -/
  kernel : Kernel
  /-- Process responsible for all assignments, including procedure calls. -/
  pid : ProcessId
  /-- Instance in which to resolve references. -/
  owner : InstanceId
  /-- Read-only signal parameters can also denote implicit signals. -/
  inputs : List (DeclId × Observation) := []
  /-- Writable signal parameters retain the caller's selected driver leaves. -/
  aliases : List (DeclId × Concurrent.Selected) := []
  /-- Concrete subtypes of process variables, formals and call-local declarations. -/
  objects : List (DeclId × Concurrent.SubtypeInstance) := []
  /-- Sequential loop parameters, distinct from elaborated generate parameters. -/
  loopParameters : List DeclId := []
  /-- Active subprogram declarations, used to reject recursive expansion. -/
  calls : List DeclId := []

/-- Parameter association can insert a subtype check around an actual.
Keep that check on value reads, but address the original object for writes. -/
private def actualName : Expr → Expr
  | {term := .checkSubtype _ inner, ..} => actualName inner
  | e => e

/-- Resolve names once, rejecting dynamic selectors instead of freezing their
initial values into the process. -/
def selection (ctx : Context) (expr : Expr) : Result Concurrent.Selected := do
  let expr := actualName expr
  unless Concurrent.staticName 1024 expr do
    errorAt expr.origin .unsupported "simulation requires a static signal selection"
  if let .reference id := expr.term then
    if let some selected := ctx.aliases.lookup id then return selected
  Concurrent.selectSignal ctx.kernel.design ctx.owner expr

/-- Compile all processes against one registry so identical attributes have
a single history and a single wake-up deadline. -/
abbrev Compile := StateT (Array ImplicitSignal) Result

/-- Evaluate a static interval in the owning instance, including generic bounds. -/
def interval (ctx : Context) (args : List Expr) : Result Nat := do
  let some arg := args.head? | return 0
  let .number n ← Concurrent.evaluate ctx.kernel.design ctx.owner arg
    | errorAt arg.origin .typeMismatch "expected a static time interval"
  let some duration := Duration.ofRat? n .fs
    | errorAt arg.origin .invalidLiteral "expected nonnegative whole femtoseconds"
  return duration.timeFs

/-- Allocate the source first, so nested attributes observe all of their
dependencies in the same update phase. The source slots include instance identity. -/
def observe (ctx : Context) : Nat → Expr → Compile Observation
  | 0, e => liftM (errorAt e.origin .unsupported "signal attribute nesting limit exceeded")
  | fuel + 1, e => do
    let e := actualName e
    if let .reference id := e.term then
      if let some source := ctx.inputs.lookup id then return source
    if let .attribute_ (.value base) name args := e.term then
      let source ← observe ctx fuel base
      let timeFs ← interval ctx args
      let kind ← match name with
        | "stable" => pure (ImplicitKind.stable timeFs)
        | "quiet" => pure (.quiet timeFs)
        | "transaction" => pure .transaction
        | "delayed" => pure (.delayed timeFs)
        | _ => liftM (errorAt e.origin .typeMismatch "expected a signal-valued attribute")
      let signals ← get
      let index ← match signals.findIdx? (fun s => s.source == source && s.kind == kind) with
        | some i => pure i
        | none => do
          set (signals.push {source, kind, origin := e.origin})
          pure signals.size
      return {slots := [ctx.kernel.routes.size + index], assemble := false}
    let selected ← selection ctx e
    return {
      slots := selected.leaves.map ctx.kernel.slot
      assemble := !selected.subtype.indices.isEmpty }

/-- A compiler for expressions at the current subprogram nesting depth. -/
abbrev CompileRead := Context → Expr → Compile ReadValue

/-- A target captures the destination once, before a procedure can suspend. -/
abbrev Target := Snapshot → Locals → Runtime WriteValue

/-- Recognize the access type declared by STD.TEXTIO. Only its local
variables can store a designated string during simulation. -/
def isLine (library : Library) (type : TypeId) : Bool :=
  let decl := library.types[type.index]?.bind (·.declaration)
  decl.bind (textIOName? library) == some "line"

/-- Enforce scalar bounds and constrained array lengths at assignment and call boundaries. -/
def checkValue (ctx : Context) (subtype : Concurrent.SubtypeInstance) (origin : Origin)
    (value : Value) : Result Unit := do
  let library := ctx.kernel.design.program.behavior.library
  if isLine library subtype.type.template && valueHasType library 1024 Builtin.string value then
    return
  if subtype.indices.isEmpty && !subtype.components.isEmpty then
    if let .array _ := value then
      unless valueHasType library 1024 subtype.type.template value do
        errorAt origin .typeMismatch "array value has the wrong element type"
      return
  if let .array items := value then
    if let [bounds] := subtype.indices then
      if let some length := bounds.length then
        if items.length != length then
          errorAt origin .typeMismatch s!"array length {items.length} does not match target length {length}"
  unless Concurrent.valueInSubtype library 1024 subtype value do
    errorAt origin .typeMismatch "value violates its declared subtype"

/-- Bounds belong to the selected expression. Only a direct reference
uses the root object's bounds. A slice has its own range and an indexed
array of arrays has the element subtype. Signal reads use live slots. -/
def valueBounds? (ctx : Context) (base : Expr) : Option Concurrent.SubtypeInstance := do
  let design := ctx.kernel.design
  let some id := denotedObject base
    | (Concurrent.inferExpressionSubtype design ctx.owner base).toOption
  if let some localType := ctx.objects.lookup id then
    if let .reference _ := base.term then return localType
  else
    let .object obj ← design.program.behavior.library.bindings[id.index]?.join | none
    guard ([ObjectClass.constant, .generic_].contains obj.class_)
  (Concurrent.inferExpressionSubtype design ctx.owner base).toOption

/-- Field positions depend only on the prefix type. Index values depend
on the current activation. Even for a static slice, defer endpoint checks
until execution reaches the access. -/
def selectionStep (read : CompileRead) (ctx : Context) (e : Expr) :
    Compile (Snapshot → Locals → Runtime SelectionStep) := do
  match e.term with
  | .field base field =>
    let step ← SelectionStep.recordField ctx.kernel.design.program.behavior.library base.type field e.origin
    return fun _ _ => pure step
  | .index base indices =>
    let some source := valueBounds? ctx base
      | errorAt base.origin .unsupported "array prefix has no concrete bounds"
    let readers ← indices.mapM fun index => do return (← read ctx index, index.origin)
    return fun snapshot locals => do
      let values ← readers.mapM fun (load, site) => do return (← load snapshot locals, site)
      liftM <| SelectionStep.index source.indices values e.origin
  | .slice base range =>
    let some source := valueBounds? ctx base
      | errorAt base.origin .unsupported "slice prefix has no concrete bounds"
    let [bounds] := source.indices | errorAt e.origin .unsupported "expected a constrained vector"
    if range.left.staticness == .dynamic || range.right.staticness == .dynamic then
      errorAt e.origin .unsupported "variable slices require static bounds"
    let slice ← Concurrent.evaluateBounds ctx.kernel.design ctx.owner range
    return fun _ _ => liftM <| SelectionStep.span bounds slice e.origin
  | _ => errorAt e.origin .invalidCore "expected a field, element or slice"

/-- Capture variable indices in prefix order, before a procedure can wait.
Each step uses its immediate prefix's subtype. -/
private def targetPath (read : CompileRead) (ctx : Context) :
    Nat → Expr → Compile (Snapshot → Locals → Runtime (List SelectionStep))
  | 0, e => errorAt e.origin .unsupported "variable selection exceeds depth limit"
  | fuel + 1, e => do
    match e.term with
    | .reference _ => return fun _ _ => pure []
    | .field base _ | .index base _ | .slice base _ =>
      let path ← targetPath read ctx fuel base
      let step ← selectionStep read ctx e
      return fun snapshot locals => do
        return (← path snapshot locals) ++ [← step snapshot locals]
    | _ => errorAt e.origin .unsupported "expected a variable, field, array element or slice"

/-- Replace a local value or one of its subelements. Keep its frame position
so popping a procedure frame preserves writes to enclosing variables. -/
def variableTarget (read : CompileRead) (ctx : Context) (e : Expr) : Compile Target := do
  let e := actualName e
  let some id := denotedObject e | errorAt e.origin .unsupported "expected a variable name"
  let some subtype := ctx.objects.lookup id
    | errorAt e.origin .unsupported "assignment requires a local variable"
  let capture ← targetPath read ctx 1024 e
  return fun snapshot locals => do
    let path ← capture snapshot locals
    return fun replacement current => do
      let some old := current.lookup id | errorAt e.origin .invalidCore "unbound variable"
      let value ← SelectionStep.update e.origin replacement path old
      checkValue ctx subtype e.origin value
      return current.map fun (key, previous) => (key, if key == id then value else previous)

/-- Values of process variables are computed once when their instance is elaborated. -/
def processLocals (ctx : Context) : Result (Context × Locals) := do
  let design := ctx.kernel.design
  let mut objects := []
  let mut locals := []
  for oid in design.instances[ctx.owner.index]!.objects do
    let obj := design.objects[oid.index]!
    if obj.class_ != .variable then continue
    let some value := obj.initial
      | errorAt (← design.program.behavior.library.names.getDeclaration obj.declaration).origin
          .unsupported "process variable has no supported initial value"
    objects := (obj.declaration, obj.subtype) :: objects
    locals := (obj.declaration, value) :: locals
  return ({ctx with objects}, locals)

/-- The body, types and parameter bindings for a single call site. -/
structure Subprogram where
  /-- Lexical context used to compile statements in the body. -/
  context : Context
  /-- Actuals and declarations evaluated afresh at each call. -/
  enter : EnterFrame
  /-- Body resolved through the subprogram declaration or its completion. -/
  body : Behavior.Body
  /-- Initializer expressions whose signal reads affect process(all). -/
  initializers : List Expr

/-- Read a subtype's default value when a declaration has no initializer. -/
private def defaultRead (ctx : Context) (subtype : Concurrent.SubtypeInstance)
    (origin : Origin) : Result ReadValue := do
  let some value ← Concurrent.initialDefault ctx.kernel.design ctx.owner subtype
    | errorAt origin .unsupported "local object requires definite bounds or an initializer"
  return fun _ _ => pure value

/-- Resolve parameters against the body declaration, which can differ from
the public specification in an imported package. Constant and variable inputs
are captured in the caller, while signal parameters retain their identities. -/
def subprogram (read : CompileRead) (ctx : Context) (id : DeclId) (args : List Expr)
    (origin : Origin) : Compile Subprogram := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let some body := design.program.behavior.bodyFor? id
    | errorAt origin .unsupported "subprogram body is unavailable during simulation"
  let .subprogram owner := body.owner | errorAt origin .invalidCore "expected a subprogram body"
  if ctx.calls.contains owner then
    errorAt origin .unsupported "recursive subprogram calls are not supported"
  let .callable signature ← Behavior.binding library owner
    | errorAt origin .invalidCore "missing subprogram signature"
  unless signature.parameters.length == args.length do
    errorAt origin .invalidCore "subprogram argument count mismatch"
  let mut nested := {ctx with calls := owner :: ctx.calls}
  let mut parameters := #[]
  for formal in signature.parameters, actual in args do
    let some key := formal.declaration | errorAt origin .invalidCore "unnamed subprogram formal"
    if formal.class_ == .signal then
      if formal.mode == .in_ then
        nested := {nested with inputs := (key, ← observe ctx 1024 actual) :: nested.inputs}
      else
        nested := {nested with aliases := (key, ← selection ctx actual) :: nested.aliases}
      continue
    unless [.constant, .variable].contains formal.class_ do
      errorAt origin .unsupported "expected a constant, signal or variable parameter"
    let inferred := match (actualName actual).term with
      | .reference id => ctx.objects.lookup id
      | _ => none
    let subtype ← Concurrent.specialize design ctx.owner formal.subtype
      (inferred.orElse fun _ => (Concurrent.inferExpressionSubtype design ctx.owner actual).toOption)
    let input ← if formal.mode == .out then liftM (defaultRead ctx subtype origin)
      else read ctx actual
    let output ← if formal.mode == .in_ then pure none
      else some <$> variableTarget read ctx actual
    parameters := parameters.push (key, subtype, input, output)
    nested := {nested with objects := (key, subtype) :: nested.objects}
  let mut declarations := #[]
  let mut initializers := []
  for key in library.names.scopes[body.scope.index]!.declarations do
    let some (.object obj) := library.bindings[key.index]?.join | continue
    if obj.class_ == .parameter then continue
    let site := (← library.names.getDeclaration key).origin
    unless [.constant, .variable].contains obj.class_ do
      errorAt site .unsupported "unsupported subprogram declaration"
    let subtype ← Concurrent.specialize design ctx.owner obj.subtype
    let init ← match obj.initial with
      | some e => do
        initializers := e :: initializers
        read nested e
      | none => liftM (defaultRead ctx subtype site)
    declarations := declarations.push (key, subtype, init, site)
    nested := {nested with objects := (key, subtype) :: nested.objects}
  let enter : EnterFrame := fun snapshot caller => do
    let mut locals := caller
    let mut outputs := []
    for (key, subtype, input, output) in parameters do
      let value ← input snapshot caller
      checkValue ctx subtype origin value
      locals := (key, value) :: locals
      if let some target := output then
        outputs := (key, ← target snapshot caller) :: outputs
    for (key, subtype, init, site) in declarations do
      let value ← init snapshot locals
      checkValue ctx subtype site value
      locals := (key, value) :: locals
    return (locals, outputs.reverse)
  return {context := nested, enter, body, initializers}

end LeanVHDL.Simulation.Compiler
