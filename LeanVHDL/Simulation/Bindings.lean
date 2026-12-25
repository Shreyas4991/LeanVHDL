/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Selections
import LeanVHDL.Simulation.History
import LeanVHDL.Simulation.Storage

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

/-- A file or protected object can be elaborated statically or owned by a call frame. -/
abbrev Handle := Locals → Runtime Nat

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
  /-- Named array constraints stored once per subprogram invocation. -/
  localBounds : List (SubtypeId × DeclId) := []
  /-- Sequential loop parameters, distinct from elaborated generate parameters. -/
  loopParameters : List DeclId := []
  /-- Active subprogram declarations, used to defer recursive calls. -/
  calls : List DeclId := []
  /-- Handles for file and protected formals or local declarations. -/
  handles : List (DeclId × Handle) := []
  /-- Receiver of each private variable visible in a method. -/
  receivers : List (DeclId × Handle) := []

/-- Resolve an object by lexical instance, respecting aliases installed at call entry. -/
def Context.handle (ctx : Context) (id : DeclId) (site : Origin) : Result Handle := do
  if let some handle := ctx.handles.lookup id then return handle
  match textIOName? ctx.kernel.design.program.behavior.library id with
  | some "input" => return fun _ => pure FileIO.input
  | some "output" => return fun _ => pure FileIO.output
  | _ =>
    let some oid := Concurrent.findObject ctx.kernel.design ctx.owner id
      | errorAt site .invalidBinding "missing file or protected object"
    return fun _ => pure (Concurrent.objectHandle oid.index)

/-- A file formal aliases the entire object, including its cursor and open mode. -/
def fileHandle (ctx : Context) (file : Expr) : Result Handle := do
  let some id := denotedObject file | errorAt file.origin .typeMismatch "expected a file object"
  ctx.handle id file.origin

/-- Look up a variable in the current receiver, or in the ordinary local frame. -/
def Context.local (ctx : Context) (locals : Locals) (id : DeclId) (site : Origin) : Runtime Operand := do
  let values ← if let some receiver := ctx.receivers.lookup id then do
      let key ← receiver locals
      pure ((← get).storage.members.getD key [])
    else pure locals
  let some obj := values.lookup id | errorAt site .invalidCore "unbound local object"
  return obj

/-- Parameter association can insert a subtype check around an actual.
Keep that check on value reads, but address the original object for writes. -/
def actualName : Expr → Expr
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

/-- A signal input can refer to an implicit signal through several procedure calls.
It has history slots but no physical driver addresses in the elaborated design. -/
def Context.usesObservation (ctx : Context) (e : Expr) : Bool :=
  isImplicitSignal e || (denotedObject e).any (fun id => (ctx.inputs.lookup id).isSome)

/-- Select a record field, array element or slice of a read-only observation.
Use the same ordinal offsets and scalar widths as the driver network. -/
private def selectObservation (ctx : Context) (source : Observation) (e : Expr) :
    Result Observation := do
  let some shape := source.shape | errorAt e.origin .typeMismatch "expected a composite signal"
  let design := ctx.kernel.design
  let (subtype, slots) ← match e.term with
    | .field base field => do
      let .field position ← SelectionStep.recordField design.program.behavior.library base.type field e.origin
        | errorAt e.origin .invalidCore "invalid record position"
      shape.fieldLeaves source.slots position
    | .index _ indices => do
      let values ← indices.mapM fun index => do
        return (← Concurrent.evaluate design ctx.owner index, index.origin)
      let .element position ← SelectionStep.index shape.indices values e.origin
        | errorAt e.origin .invalidCore "invalid array position"
      shape.regionLeaves source.slots position
    | .slice _ range => do
      let [bounds] := shape.indices | errorAt e.origin .typeMismatch "expected one dimension"
      let slice ← Concurrent.evaluateBounds design ctx.owner range
      let .slice start _ ← SelectionStep.span bounds slice e.origin
        | errorAt e.origin .invalidCore "invalid slice position"
      shape.regionLeaves source.slots start (some slice)
    | _ => errorAt e.origin .invalidCore "expected a composite signal selection"
  return {slots, shape := some subtype}

/-- Reuse an existing attribute and its timer. The registry index names
the queue, while the history interval holds all leaves of its result. -/
private def registerAttribute (ctx : Context) (source : Observation) (name : String)
    (args : List Expr) (origin : Origin) : Compile Observation := do
  let timeFs ← interval ctx args
  let kind ← match name with
    | "stable" => pure (ImplicitKind.stable timeFs)
    | "quiet" => pure (.quiet timeFs)
    | "transaction" => pure .transaction
    | "delayed" => pure (.delayed timeFs)
    | _ => liftM (errorAt origin .typeMismatch "expected a signal-valued attribute")
  let signals ← get
  if let some previous := signals.find? (fun s => s.source == source && s.kind == kind) then
    return previous.output
  let firstSlot := match signals.back? with
    | none => ctx.kernel.routes.size
    | some last => last.firstSlot + last.width
  let signal : ImplicitSignal := {source, kind, firstSlot, origin}
  set (signals.push signal)
  return signal.output

/-- Allocate the source first, so nested attributes observe all of their
dependencies in the same update phase. The source slots include instance identity. -/
def observe (ctx : Context) : Nat → Expr → Compile Observation
  | 0, e => liftM (errorAt e.origin .unsupported "signal attribute nesting limit exceeded")
  | fuel + 1, e => do
    let e := actualName e
    match e.term with
    | .reference id =>
      if let some source := ctx.inputs.lookup id then return source
    | .attribute_ (.value base) name args =>
      return ← registerAttribute ctx (← observe ctx fuel base) name args e.origin
    | .field base _ | .index base _ | .slice base _ =>
      if ctx.usesObservation e then
        return ← selectObservation ctx (← observe ctx fuel base) e
    | _ => pure ()
    let selected ← selection ctx e
    return {slots := selected.leaves.map ctx.kernel.slot, shape := some selected.subtype}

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
  let ascending ← range.ascending.mapM (read ctx)
  return fun snapshot locals => do
    let mut direction := range.direction
    if let some load := ascending then
      if (← load snapshot locals) == boolValue false then
        direction := if direction == .to then .downto else .to
    if let some key := range.directionOf then
      let parameter := (locals.lookup key).map (·.indices)
      let signal := (ctx.aliases.lookup key).map (·.subtype.indices)
      let some actual := (parameter <|> signal).bind (·[range.dimension]?)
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

/-- A subtype can depend on an enclosing formal or a previously
elaborated local subtype, even several fields below the object name. -/
private def runtimeBounds (ctx : Context) (library : Library) : Nat → SubtypeId → Bool
  | 0, _ => false
  | fuel + 1, sid => Id.run do
    let source := library.subtypes[sid.index]!
    if (ctx.localBounds.lookup (source.inherited.getD sid)).isSome then return true
    if let .array ranges := source.constraint then
      if ranges.any fun r => r.any fun x => x.directionOf.isSome ||
          x.left.staticness == .dynamic || x.right.staticness == .dynamic then return true
    match source.shape library.types[source.base.index]!.shape with
    | .array _ child => return runtimeBounds ctx library fuel child
    | .record fields => return fields.any fun f => runtimeBounds ctx library fuel f.2
    | _ => return false

/-- A compiled subtype pairs a template for subsequent name resolution
with the concrete constraints for the current activation. -/
private abbrev SubtypeReader := Concurrent.SubtypeInstance ×
  (Snapshot → Locals → Runtime Concurrent.SubtypeInstance)

/-- Compile open or dynamic constraints recursively. Each array has one
element subtype even when it contains many elements. Read a named
constraint from the declaration slot instead of repeating its expressions. -/
private def subtypeReader (read : CompileRead) (ctx : Context) :
    Nat → SubtypeId → Compile SubtypeReader
  | 0, _ => errorAt {} .invalidCore "recursive composite subtype"
  | fuel + 1, sid => do
    let design := ctx.kernel.design
    let library := design.program.behavior.library
    let source := library.subtypes[sid.index]!
    if let some fixed := Concurrent.instanceSubtype? design ctx.owner sid then
      return (fixed, fun _ _ => pure fixed)
    unless runtimeBounds ctx library (fuel + 1) sid do
      let fixed ← Concurrent.specialize design ctx.owner sid
      return (fixed, fun _ _ => pure fixed)
    let children := match source.shape library.types[source.base.index]!.shape with
      | .array _ child => [child]
      | .record fields => fields.map Prod.snd
      | _ => []
    let parts ← children.mapM (subtypeReader read ctx fuel)
    let template : Concurrent.SubtypeInstance := {
      template := sid, type := Concurrent.typeIdentity design ctx.owner source.base
      resolved := source.resolution.isSome, components := parts.map Prod.fst}
    if let some key := ctx.localBounds.lookup (source.inherited.getD sid) then
      return (template, fun _ locals => do
        let some saved := locals.lookup key | errorAt {} .invalidCore "missing local subtype bounds"
        return template.fillOpen saved.indices saved.components)
    let ranges := match source.constraint with
      | .array rs => rs.filterMap id
      | _ => []
    let loads ← ranges.mapM (readRange read ctx)
    return (template, fun snapshot locals => do
      let indices ← loads.mapM (· snapshot locals)
      let components ← parts.mapM fun (_, load) => load snapshot locals
      return {template with indices, components})

/-- Most subtypes are fixed at elaboration. A local declaration or
slice can instead depend on a parameter or a loop variable. -/
def compileSubtype (read : CompileRead) (ctx : Context) (sid : SubtypeId) :
    Compile (Concurrent.SubtypeInstance × (Snapshot → Locals → Runtime Concurrent.SubtypeInstance)) :=
  subtypeReader read ctx ctx.kernel.design.program.behavior.library.types.size sid

/-- At a call or assignment, carry actual ranges through every open
component. Constrained components keep their own positional labels. -/
def bindOperand (target : Concurrent.SubtypeInstance) (source : Operand) (origin : Origin) :
    Result Concurrent.SubtypeInstance := do
  target.checkDimensions source.indices source.components origin
  return target.fillOpen source.indices source.components

/-- A target captures the destination once, before a procedure can suspend. -/
abbrev Target := Snapshot → Locals → Runtime WriteValue

/-- Enforce scalar bounds and constrained array lengths at assignment and call boundaries. -/
def checkValue (ctx : Context) (subtype : Concurrent.SubtypeInstance) (origin : Origin)
    (value : Value) : Runtime Unit := do
  let library := ctx.kernel.design.program.behavior.library
  if let some sid := library.subtypes[subtype.template.index]!.designated then
    if value != .null_ then
      let (_, obj) ← designated value origin
      let required ← Concurrent.specialize ctx.kernel.design ctx.owner sid
      unless Concurrent.valueInSubtype library 1024 required obj.value do
        errorAt origin .typeMismatch "designated value violates the access subtype"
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

/-- Each prefix supplies the subtype for the next selector. Keeping the
path and final subtype together avoids reevaluating slice endpoints and
indices to determine the bounds of an OUT or INOUT parameter. -/
private abbrev SelectTarget := Snapshot → Locals → Concurrent.SubtypeInstance →
  Runtime (List SelectionStep × Concurrent.SubtypeInstance)

/-- Resolve one selector against the subtype of its immediate prefix. -/
private def selectionStep (read : CompileRead) (ctx : Context) (e : Expr) :
    Compile SelectTarget := do
  match e.term with
  | .field base field =>
    let step ← SelectionStep.recordField ctx.kernel.design.program.behavior.library base.type field e.origin
    let .field pos := step | errorAt e.origin .invalidCore "expected a record field"
    return fun _ _ parent => do
      let some child := parent.components[pos]? | errorAt e.origin .invalidCore "missing field subtype"
      return ([step], child)
  | .index _ indices =>
    let readers ← indices.mapM fun index => do return (← read ctx index, index.origin)
    return fun snapshot locals parent => do
      let values ← readers.mapM fun (load, site) => do return (← load snapshot locals, site)
      let step ← SelectionStep.index parent.indices values e.origin
      let some child := parent.components.head? | errorAt e.origin .invalidCore "missing element subtype"
      return ([step], child)
  | .slice _ range =>
    let slice ← readRange read ctx range
    return fun snapshot locals parent => do
      let [bounds] := parent.indices | errorAt e.origin .typeMismatch "expected a constrained vector"
      let selected ← slice snapshot locals
      let step ← SelectionStep.span bounds selected e.origin
      return ([step], {parent with indices := [selected]})
  | .arrayView sid _ =>
    let (_, bounds) ← compileSubtype read ctx sid
    return fun snapshot locals parent => do
      let view ← bounds snapshot locals
      unless Concurrent.matchingDimensions view.indices parent.indices do
        errorAt e.origin .typeMismatch "array dimensions do not match target lengths"
      return ([], view.fromActual parent)
  | _ => errorAt e.origin .invalidCore "expected a field, element, view or slice"

/-- Capture variable indices in prefix order, before a procedure can wait. -/
private def targetPath (read : CompileRead) (ctx : Context) : Nat → Expr → Compile SelectTarget
  | 0, e => errorAt e.origin .unsupported "variable selection exceeds depth limit"
  | fuel + 1, e => do
    match e.term with
    | .reference _ | .dereference _ => return fun _ _ root => pure ([], root)
    | .arrayView _ base | .field base _ | .index base _ | .slice base _ =>
      let path ← targetPath read ctx fuel base
      let step ← selectionStep read ctx e
      return fun snapshot locals root => do
        let (prior, parent) ← path snapshot locals root
        let (suffix, child) ← step snapshot locals parent
        return (prior ++ suffix, child)
    | _ => errorAt e.origin .unsupported "expected a variable, field, array element or slice"

/-- Find the last access boundary of a selected target. A field after that
boundary belongs to the designated variable, not the access variable. -/
private partial def accessBase (e : Expr) : Option (Expr × Expr) :=
  match e.term with
  | .dereference base => some (base, e)
  | .arrayView _ base | .field base _ | .index base _ | .slice base _ => accessBase base
  | _ => none

/-- A variable selected once at call entry. Its input value is read lazily,
and copy-back uses the latest enclosing value to preserve adjacent writes. -/
structure CapturedVariable where
  /-- Concrete bounds at the selected level, including a slice's endpoints. -/
  subtype : Concurrent.SubtypeInstance
  /-- Read the selected object without evaluating its selectors again. -/
  load : Runtime Value
  /-- Assign through the captured path or heap address. -/
  write : WriteValue

/-- Select the subobject reached by a previously evaluated target path. -/
private def selectedValue (path : List SelectionStep) (origin : Origin) (value : Value) : Runtime Value :=
  liftM (path.foldlM (fun v step => step.select v origin) value)

/-- Capture the destination address before a call. At copy-back, read the
latest contents so writes through other aliases to adjacent fields survive. -/
private def heapTarget (read : CompileRead) (ctx : Context) (e base root : Expr) :
    Compile (Snapshot → Locals → Runtime CapturedVariable) := do
  let load ← read ctx base
  let some sid := root.subtype | errorAt root.origin .invalidCore "missing designated subtype"
  let (subtype, _) ← compileSubtype read ctx sid
  let capture ← targetPath read ctx 1024 e
  return fun snapshot locals => do
    let pointer ← load snapshot locals
    let (address, obj) ← designated pointer e.origin
    let root := subtype.fillOpen obj.indices obj.components
    let (path, selected) ← capture snapshot locals root
    return ⟨selected, selectedValue path e.origin obj.value, fun replacement current => do
      let (_, old) ← designated pointer e.origin
      let value ← SelectionStep.update e.origin replacement path old.value
      checkValue ctx root e.origin value
      modify fun state => {state with storage.heap := state.storage.heap.insert address {old with value}}
      return current⟩

/-- Update just the nearest frame containing a declaration. Recursive calls
can have the same declaration ID in several frames. -/
private def replaceLocal (locals : Locals) (id : DeclId) (value : Value) : Locals :=
  locals.modify (locals.findIdx (·.1 == id)) fun (key, previous) => (key, {previous with value})

/-- Compile a writable name, preserving receiver identity and selector order. -/
def captureVariable (read : CompileRead) (ctx : Context) (e : Expr) :
    Compile (Snapshot → Locals → Runtime CapturedVariable) := do
  let e := actualName e
  if let some (base, root) := accessBase e then return ← heapTarget read ctx e base root
  let some id := denotedObject e | errorAt e.origin .unsupported "expected a variable name"
  let some subtype := ctx.objects.lookup id
    | errorAt e.origin .unsupported "assignment requires a local variable"
  let capture ← targetPath read ctx 1024 e
  return fun snapshot locals => do
    let obj ← ctx.local locals id e.origin
    let root := subtype.fillOpen obj.indices obj.components
    let (path, selected) ← capture snapshot locals root
    let receiver ← (ctx.receivers.lookup id).mapM (· locals)
    let load : Runtime Value := do
      selectedValue path e.origin (← ctx.local locals id e.origin).value
    return ⟨selected, load, fun replacement current => do
      let old ← ctx.local current id e.origin
      let value ← SelectionStep.update e.origin replacement path old.value
      checkValue ctx root e.origin value
      if let some key := receiver then
        let members := (← get).storage.members
        let values := replaceLocal (members.getD key []) id value
        modify fun state => {state with storage.members := members.insert key values}
        return current
      return replaceLocal current id value⟩

/-- Ordinary assignments need only the writer for the selected variable. -/
def variableTarget (read : CompileRead) (ctx : Context) (e : Expr) : Compile Target := do
  let capture ← captureVariable read ctx e
  return fun snapshot locals => do return (← capture snapshot locals).write

/-- Values of process variables are computed once when their instance is elaborated. -/
def processLocals (ctx : Context) : Result (Context × Locals) := do
  let design := ctx.kernel.design
  let mut objects := []
  let mut locals : Locals := []
  for oid in design.instances[ctx.owner.index]!.objects do
    let obj := design.objects[oid.index]!
    if obj.class_ != .variable then continue
    let shape := design.program.behavior.library.types[obj.subtype.type.template.index]!.shape
    if shape matches .protected_ .. then continue
    let value := obj.initial.getD .null_
    objects := (obj.declaration, obj.subtype) :: objects
    locals := (obj.declaration, Operand.ofSubtype value obj.subtype) :: locals
  return ({ctx with objects}, locals)

end LeanVHDL.Simulation.Compiler
