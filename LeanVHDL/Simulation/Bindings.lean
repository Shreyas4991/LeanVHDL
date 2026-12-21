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
  /-- Process subtypes and call templates. A frame's operands hold
  the actual index ranges of open formals and dynamic locals. -/
  objects : List (DeclId × Concurrent.SubtypeInstance) := []
  /-- Sequential loop parameters, distinct from elaborated generate parameters. -/
  loopParameters : List DeclId := []
  /-- Active subprogram declarations, used to defer recursive calls. -/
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
  Concurrent.selectSignal ctx.kernel.design ctx.owner expr (views := ctx.aliases)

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
      return {slots := [ctx.kernel.routes.size + index]}
    let selected ← selection ctx e
    return {
      slots := selected.leaves.map ctx.kernel.slot
      shape := some selected.subtype }

/-- A compiler for expressions at the current subprogram nesting depth. -/
abbrev CompileRead := Context → Expr → Compile ReadValue

/-- Read an actual or a return expression together with its bounds. -/
abbrev CompileOperand := Context → Expr → Compile ReadOperand

/-- Scalar instructions and primitive operations consume just the contents. -/
def contents (compile : CompileOperand) : CompileRead := fun ctx e => do
  let load ← compile ctx e
  return fun snapshot locals => do return (← load snapshot locals).value

/-- Capture both endpoints at the point of use. An open formal obtains
its direction from the actual dimension, including for REVERSE_RANGE. -/
def readRange (read : CompileRead) (ctx : Context) (range : DiscreteRange) :
    Compile (Snapshot → Locals → Runtime Concurrent.Bounds) := do
  let left ← read ctx range.left
  let right ← read ctx range.right
  return fun snapshot locals => do
    let mut direction := range.direction
    if let some key := range.directionOf then
      let some actual := (locals.lookup key).bind (·.indices[range.dimension]?)
        | errorAt range.left.origin .unsupported "formal RANGE lacks actual bounds"
      if actual.direction == .downto then
        direction := if direction == .to then .downto else .to
    return {left := ← left snapshot locals, right := ← right snapshot locals, direction}

/-- Compile a signal name down to its longest static prefix. Read each
remaining selector once in the assigning activation, before any delayed
transactions are projected onto the selected drivers. -/
def signalTarget (read : CompileRead) (ctx : Context) :
    Nat → Expr → Compile (Snapshot → Locals → Runtime Concurrent.Selected)
  | 0, e => errorAt e.origin .unsupported "signal selection exceeds depth limit"
  | fuel + 1, e => do
    if Concurrent.staticName (fuel + 1) e then
      let view ← selection ctx e
      return fun _ _ => pure view
    match e.term with
    | .field base field =>
      let load ← signalTarget read ctx fuel base
      let .field position ← SelectionStep.recordField ctx.kernel.design.program.behavior.library
          base.type field e.origin | errorAt e.origin .invalidCore "invalid record position"
      return fun snapshot locals => do
        liftM <| (← load snapshot locals).field position
    | .index base indices =>
      let load ← signalTarget read ctx fuel base
      let readers ← indices.mapM fun index => do return (← read ctx index, index.origin)
      return fun snapshot locals => do
        let view ← load snapshot locals
        let values ← readers.mapM fun (get, site) => do return (← get snapshot locals, site)
        let .element position ← SelectionStep.index view.subtype.indices values e.origin
          | errorAt e.origin .invalidCore "invalid element position"
        liftM <| view.region position
    | .slice base range =>
      let load ← signalTarget read ctx fuel base
      let endpoints ← readRange read ctx range
      return fun snapshot locals => do
        let view ← load snapshot locals
        let [source] := view.subtype.indices | errorAt e.origin .typeMismatch "expected one dimension"
        let bounds ← endpoints snapshot locals
        let .slice start _ ← SelectionStep.span source bounds e.origin
          | errorAt e.origin .invalidCore "invalid slice position"
        liftM <| view.region start (some bounds)
    | _ => errorAt e.origin .unsupported "expected a signal name"

/-- Most subtypes are fixed at elaboration. A local declaration or
slice can instead depend on a parameter or a loop variable. Compile those
endpoints here and read them only when the declaration or expression runs. -/
def compileSubtype (read : CompileRead) (ctx : Context) (sid : SubtypeId) :
    Compile (Concurrent.SubtypeInstance × (Snapshot → Locals → Runtime Concurrent.SubtypeInstance)) := do
  let design := ctx.kernel.design
  let source := design.program.behavior.library.subtypes[sid.index]!
  if let .array ranges := source.constraint then
    let ranges := ranges.filterMap id
    if ranges.any fun r => r.directionOf.isSome || r.left.staticness == .dynamic ||
        r.right.staticness == .dynamic then
      let template ← Concurrent.arrayTemplate design ctx.owner sid
      let loads ← ranges.mapM (readRange read ctx)
      return (template, fun snapshot locals => do
        return {template with indices := ← loads.mapM (· snapshot locals)})
  let subtype ← Concurrent.specialize design ctx.owner sid
  return (subtype, fun _ _ => pure subtype)

/-- Return a constrained view of an open formal. A constrained destination
changes the index labels, never the number of positions per dimension. -/
def withBounds (subtype : Concurrent.SubtypeInstance) (indices : List Concurrent.Bounds)
    (origin : Origin) : Result Concurrent.SubtypeInstance := do
  if subtype.indices.isEmpty then return {subtype with indices}
  if subtype.indices.length > 1 then
    if indices.isEmpty then errorAt origin .unsupported "missing source array dimensions"
    unless Concurrent.matchingDimensions subtype.indices indices do
      errorAt origin .typeMismatch "array dimensions do not match target lengths"
  return subtype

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

/-- Resolve the bounds of a writable name in the current call frame.
A slice supplies its own endpoints for a subsequent nested selection. -/
private def targetIndices (read : CompileRead) (ctx : Context) (base : Expr) :
    Compile (Snapshot → Locals → Runtime (List Concurrent.Bounds)) := do
  match base.term with
  | .reference id =>
    return fun _ locals => do
      let some obj := locals.lookup id | errorAt base.origin .invalidCore "unbound target"
      return obj.indices
  | .arrayView sid _ =>
    let (_, bounds) ← compileSubtype read ctx sid
    return fun snapshot locals => do return (← bounds snapshot locals).indices
  | .slice _ range =>
    let load ← readRange read ctx range
    return fun snapshot locals => do return [← load snapshot locals]
  | _ =>
    let some source := valueBounds? ctx base
      | errorAt base.origin .unsupported "array prefix has no concrete bounds"
    return fun _ _ => pure source.indices

/-- Resolve the last step of a writable name. Indices and slice endpoints
are read before a procedure can suspend. -/
private def selectionStep (read : CompileRead) (ctx : Context) (e : Expr) :
    Compile (Snapshot → Locals → Runtime SelectionStep) := do
  match e.term with
  | .field base field =>
    let step ← SelectionStep.recordField ctx.kernel.design.program.behavior.library base.type field e.origin
    return fun _ _ => pure step
  | .index base indices =>
    let source ← targetIndices read ctx base
    let readers ← indices.mapM fun index => do return (← read ctx index, index.origin)
    return fun snapshot locals => do
      let values ← readers.mapM fun (load, site) => do return (← load snapshot locals, site)
      liftM <| SelectionStep.index (← source snapshot locals) values e.origin
  | .slice base range =>
    let source ← targetIndices read ctx base
    let slice ← readRange read ctx range
    return fun snapshot locals => do
      let [bounds] ← source snapshot locals | errorAt e.origin .unsupported "expected a constrained vector"
      liftM <| SelectionStep.span bounds (← slice snapshot locals) e.origin
  | _ => errorAt e.origin .invalidCore "expected a field, element or slice"

/-- Capture variable indices in prefix order, before a procedure can wait.
Each step uses its immediate prefix's subtype. -/
private def targetPath (read : CompileRead) (ctx : Context) :
    Nat → Expr → Compile (Snapshot → Locals → Runtime (List SelectionStep))
  | 0, e => errorAt e.origin .unsupported "variable selection exceeds depth limit"
  | fuel + 1, e => do
    match e.term with
    | .reference _ => return fun _ _ => pure []
    | .arrayView _ source =>
      let path ← targetPath read ctx fuel source
      -- A writable view can depend on two different unconstrained formals.
      -- Validate their lengths even if the operation only writes one element.
      let check ← read ctx e
      return fun snapshot locals => do
        discard (check snapshot locals)
        path snapshot locals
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
      let value ← SelectionStep.update e.origin replacement path old.value
      checkValue ctx {subtype with indices := old.indices} e.origin value
      -- A recursive caller can have the same declaration ID in an older frame.
      return current.modify (current.findIdx (·.1 == id)) fun (key, previous) =>
        (key, {previous with value})

/-- Values of process variables are computed once when their instance is elaborated. -/
def processLocals (ctx : Context) : Result (Context × Locals) := do
  let design := ctx.kernel.design
  let mut objects := []
  let mut locals : Locals := []
  for oid in design.instances[ctx.owner.index]!.objects do
    let obj := design.objects[oid.index]!
    if obj.class_ != .variable then continue
    let some value := obj.initial
      | errorAt (← design.program.behavior.library.names.getDeclaration obj.declaration).origin
          .unsupported "process variable has no supported initial value"
    objects := (obj.declaration, obj.subtype) :: objects
    locals := (obj.declaration, {value, indices := obj.subtype.indices}) :: locals
  return ({ctx with objects}, locals)

/-- The body, types and parameter bindings for a single call site. -/
structure Subprogram where
  /-- Lexical context used to compile statements in the body. -/
  context : Context
  /-- Actuals and declarations evaluated afresh at each call. -/
  enter : EnterFrame
  /-- Body resolved through the subprogram declaration or its completion. -/
  body : Behavior.Body

/-- Read a subtype's default value when a declaration has no initializer. -/
private def defaultRead (ctx : Context) (subtype : Concurrent.SubtypeInstance)
    (origin : Origin) : Result ReadValue := do
  let some value ← Concurrent.initialDefault ctx.kernel.design ctx.owner subtype
    | errorAt origin .unsupported "local object requires definite bounds or an initializer"
  return fun _ _ => pure value

/-- Resolve parameters against the body declaration, which can differ from
the public specification in an imported package. Constant and variable inputs
are captured in the caller, while signal parameters retain their identities. -/
def subprogram (compile : CompileOperand) (ctx : Context) (id : DeclId) (args : List Expr)
    (origin : Origin) : Compile Subprogram := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let read := contents compile
  let some body := design.program.behavior.bodyFor? id
    | errorAt origin .unsupported "subprogram body is unavailable during simulation"
  let .subprogram owner := body.owner | errorAt origin .invalidCore "expected a subprogram body"
  let .callable signature ← Behavior.binding library owner
    | errorAt origin .invalidCore "missing subprogram signature"
  unless signature.parameters.length == args.length do
    errorAt origin .invalidCore "subprogram argument count mismatch"
  let mut nested := {ctx with calls := owner :: ctx.calls}
  let mut parameters := #[]
  for formal in signature.parameters, actual in args do
    let some key := formal.declaration | errorAt origin .invalidCore "unnamed subprogram formal"
    if formal.class_ == .signal then
      if formal.mode == .in_ && isImplicitSignal actual then
        nested := {nested with inputs := (key, ← observe ctx 1024 actual) :: nested.inputs}
      else
        let view ← Concurrent.selectParameter design ctx.owner actual ctx.aliases
        let parameter ← view.parameter design ctx.owner formal.subtype actual.origin
        nested := {nested with aliases := (key, parameter) :: nested.aliases}
      continue
    unless [.constant, .variable].contains formal.class_ do
      errorAt origin .unsupported "expected a constant, signal or variable parameter"
    let subtype ← Concurrent.specialize design ctx.owner formal.subtype
    let input ← if formal.mode == .out then do
        let actualBounds ← if actual.term matches .aggregate _ then do
            let sid := actual.subtype.getD formal.subtype
            let inferred ← Concurrent.specialize design ctx.owner sid
            pure (fun _ _ => pure inferred.indices)
          else targetIndices read ctx (actualName actual)
        pure fun snapshot locals => do
          let concrete ← withBounds subtype (← actualBounds snapshot locals) origin
          let load ← defaultRead ctx concrete origin
          return ({value := ← load snapshot locals, indices := concrete.indices} : Operand)
      else compile ctx actual
    let destination := if formal.mode == .out then actual else parameterDestination actual
    let convert ← actual.copyOut.mapM fun id => do
      let operand : Expr := {type := subtype.type.template, subtype := some formal.subtype, term := .reference key, origin}
      let some outward := outputConversion? library id operand destination.type
        | errorAt origin .invalidCore "invalid output conversion"
      read {ctx with objects := (key, subtype) :: ctx.objects} outward
    let output ← if formal.mode == .in_ then pure none
      else if actual.term matches .aggregate _ then do
        let targets ← (Behavior.destinations actual).mapM (variableTarget read ctx)
        pure (some fun snapshot locals => do
          let writers ← targets.mapM (· snapshot locals)
          return fun value caller => do
            let parts ← distribute library actual value
            let mut updated := caller
            for write in writers, part in parts do updated ← write part updated
            return updated)
      else some <$> variableTarget read ctx destination
    parameters := parameters.push (key, subtype, input, output, convert)
    nested := {nested with objects := (key, subtype) :: nested.objects}
  let mut declarations := #[]
  for key in library.names.scopes[body.scope.index]!.declarations do
    let some (.object obj) := library.bindings[key.index]?.join | continue
    if obj.class_ == .parameter then continue
    let site := (← library.names.getDeclaration key).origin
    unless [.constant, .variable].contains obj.class_ do
      errorAt site .unsupported "unsupported subprogram declaration"
    let (subtype, bounds) ← compileSubtype read nested obj.subtype
    let init ← match obj.initial with
      | some e => do
        compile nested e
      | none => do
        pure fun snapshot locals => do
          let concrete ← bounds snapshot locals
          let load ← defaultRead ctx concrete site
          return ({value := ← load snapshot locals, indices := concrete.indices} : Operand)
    declarations := declarations.push (key, bounds, init, site)
    nested := {nested with objects := (key, subtype) :: nested.objects}
  let enter : EnterFrame := fun snapshot caller => do
    let mut locals := caller
    let mut outputs := []
    for (key, subtype, input, output, convert) in parameters do
      let value ← input snapshot caller
      let concrete ← withBounds subtype value.indices origin
      checkValue ctx concrete origin value.value
      locals := (key, {value with indices := concrete.indices}) :: locals
      if let some target := output then
        outputs := {formal := key, write := ← target snapshot caller, convert : CopyBack} :: outputs
    for (key, bounds, init, site) in declarations do
      let subtype ← bounds snapshot locals
      let value ← init snapshot locals
      let concrete ← withBounds subtype value.indices site
      checkValue ctx concrete site value.value
      locals := (key, {value with indices := concrete.indices}) :: locals
    return (← flushLocals locals, outputs.reverse)
  return {context := nested, enter, body}

end LeanVHDL.Simulation.Compiler
