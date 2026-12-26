/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Constraints
import LeanVHDL.ResolvedCore.Semantic.Concurrent.NameAttributes
import LeanVHDL.ResolvedCore.Semantic.Concurrent.Selections
import LeanVHDL.ResolvedCore.Semantic.Concurrent.Storage
import LeanVHDL.ResolvedCore.Semantic.Behavior.Matching
import LeanVHDL.Standard.TextFields

/-!
# Evaluation during hierarchy elaboration

The elaborator evaluates expressions in the context of a particular instance. This
determines generic values, object defaults, subtype bounds and the choices that select
generate branches or configuration rules.

The evaluator follows lexical scopes through functions and procedures. It keeps
local frames separate from private protected state and allocated variables.
Only declaration initialization commits changes to the elaborated design.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

/-- IMAGE and predefined conversions produce a one-based STRING. A user
function returning STRING may specify an entirely different index range. -/
def producesText (library : Library) (expr : Expr) : Bool := Id.run do
  if expr.type != Builtin.string then return false
  match expr.term with
  | .attribute_ _ "image" _ | .nameOf .. | .call (.primitive _) _ => return true
  | .call (.declaration id) _ =>
    if textIOName? library id == some "justify" then return true
    let some (.callable sig) := library.bindings[id.index]?.join | return false
    return sig.primitive.any (fun op => op != "&" && !isExtremum op)
  | _ => return false

/-- The empty conversion result has the null range 1 to 0. -/
def textBounds (size : Nat) : Bounds :=
  {left := .number 1, right := .number size, direction := .to}

/-- Bounds of an unconstrained numeric result, shared by elaboration and
runtime calls. The strength conversions delegate to STD_LOGIC_1164. -/
def numericBounds (op : String) (size : Nat) : Bounds :=
  if ["to_x01", "to_x01z", "to_ux01"].contains op then
    {left := .number 1, right := .number size, direction := .to}
  else if size == 0 then {left := .number 0, right := .number 1, direction := .downto}
  else {left := .number (size - 1), right := .number 0, direction := .downto}

/-- Derive the result of predefined concatenation from the base index
subtype (§9.2.5). Two null arrays preserve the entire right range.
Only the length controls allocation, even for an INTEGER'LEFT index. -/
def concatenationBounds (index : Bounds) (size : Nat) (right : List Bounds)
    (origin : Origin) : Result Bounds := do
  if size == 0 then
    if let [range] := right then return range
  let some left := rank? index.left | errorAt origin .invalidCore "invalid concatenation index"
  if size > index.length.getD 0 then
    errorAt origin .typeMismatch "concatenation exceeds the base index subtype"
  let offset := Int.ofNat size - 1
  let last := if index.direction == .to then left + offset else left - offset
  let bound := match index.left with
    | .enumeration _ => Value.enumeration last.toNat
    | _ => Value.number (Rat.ofInt last)
  return {index with right := bound}

/-- Look up a lexical object first. Only library package scopes are shared
across entity boundaries, even when sibling instances use the same code. -/
def findObject (design : Design) (owner : InstanceId) (declaration : DeclId) : Option ObjectId := Id.run do
  let completions := design.program.behavior.library.constantCompletions
  let declaration := (completions.lookup declaration).getD declaration
  let mut current := some owner
  for _ in [:design.instances.size+1] do
    let some id := current | break
    let some inst := design.instances[id.index]? | return none
    if let some object := inst.externalObjects.lookup declaration then return some object
    if let some object := inst.objects.find? (fun oid => (design.objects[oid.index]?).any (·.declaration == declaration)) then return some object
    current := inst.lexicalParent
  let some root := design.instances[design.root.index]? | return none
  let some decl := design.program.behavior.library.names.declarations[declaration.index]? | return none
  unless root.libraryPackages.any (fun (scope, _) => scope == decl.scope) do return none
  return root.objects.find? fun oid => (design.objects[oid.index]?).any (·.declaration == declaration)

/-- Global package types, including STANDARD.BIT, keep their declaration
identity. A type in a local package belongs to its enclosing instance. -/
def typeIdentity (design : Design) (owner : InstanceId) (type : TypeId) : TypeIdentity := Id.run do
  let library := design.program.behavior.library
  let some declaration := (library.types[type.index]?).bind (·.declaration) | return {template := type}
  let some declaration := library.names.declarations[declaration.index]? | return {template := type}
  let mut current := some owner
  for _ in [:design.instances.size+1] do
    let some id := current | break
    let some inst := design.instances[id.index]? | break
    if inst.scopes.contains declaration.scope || inst.packages.any (·.1 == declaration.scope) then return {template := type, owner := some id}
    current := inst.lexicalParent
  return {template := type}

structure EvaluationContext where
  /-- Bound nested host calls independently of the statement budget. -/
  depth : Nat := 0
  design : Design
  owner : InstanceId
  /-- Selected protected object. An unqualified helper inherits its caller's receiver. -/
  receiver : Option Receiver := none
  /-- Local protected objects and formals that borrow a caller's receiver. -/
  handles : List (DeclId × Receiver) := []
  /-- Subprogram file declarations and formals refer to connection identities. -/
  files : List (DeclId × Nat) := []
  locals : List (DeclId × Value) := []
  /-- Concrete array objects and named constraints in the current call frame. -/
  arrays : List (DeclId × SubtypeInstance) := []
  deriving Inhabited

/-- Resource accounting and optional observation of executed statements. -/
private structure EvaluationState where
  /-- Remaining expression and statement steps for this evaluation. -/
  fuel : Nat
  /-- Present only when the caller can deliver messages to a simulation. -/
  notices : Option (Array EvaluationNotice) := none
  /-- Active declaration path and first stopping severity in STANDARD order. -/
  cutoff : Option (String × Nat) := none
  /-- Access storage shared by nested calls. A preview has its own snapshot. -/
  heap : EvaluationHeap := #[]
  /-- Private fields changed or initialized in this evaluation. -/
  members : ProtectedStorage := {}
  /-- Temporary roots start beyond all elaborated objects in this snapshot. -/
  temporary : Nat := 0
  /-- Omitted when input records have been deferred to simulation. -/
  files : Option FileStore := none
  /-- Connections owned by local declarations, closed before committing. -/
  localFiles : List Nat := []
  /-- Files owned by receivers that persist into simulation. -/
  privateFiles : PrivateFiles := {}
  /-- Files in local receivers disappear at the end of this evaluation. -/
  temporaryFiles : PrivateFiles := {}

/-- A saved assignment target names a frame slot, private field or heap cell.
Capturing the address before entry makes copy-out independent of subsequent
changes to the access variable. -/
private inductive LocalRoot where
  | slot (id : DeclId)
  | cell (address : Nat)
  | member (owner : Receiver) (id : DeclId)

/-- Value formals get their own slots. A protected formal preserves the
identity of the actual, including all of its nested private receivers. -/
private inductive Argument where
  | data (value : Value)
  | borrowed (receiver : Receiver)
  | file (handle : Nat)
  deriving Inhabited

private abbrev LocalTarget := LocalRoot × List SelectionStep

private abbrev EvalM := StateT EvaluationState Initializing

/-- Stop inside the executing call, before another statement can fail or
change a file. A preview never inherits the caller's stopping policy. -/
private def recordNotice (design : Design) (notice : EvaluationNotice) : EvalM Unit := do
  let state ← get
  let some previous := state.notices | return
  let notices := previous.push {notice with files := state.files}
  if let some (path, threshold) := state.cutoff then
    let level := match notice.severity with
      | some (.enumeration n) => n
      | _ => if notice.assertion then 2 else 0
    if level ≥ threshold then
      throwThe InitializationStop {
        notices := design.initialNotices ++ notices.map (path, ·), files := state.files}
  set {state with notices := some notices}

/-- Resolve the private state of a single receiver. Changes in a call
are immediately visible to later calls in the same initializer. -/
private def receiverFields (owner : Receiver) :
    EvalM (List (DeclId × DesignatedVariable)) := do
  return (← get).members.getD owner []

/-- Look up a private declaration only in the active protected object. -/
private def member? (context : EvaluationContext) (id : DeclId) :
    EvalM (Option DesignatedVariable) := do
  let some owner := context.receiver | return none
  return (← receiverFields owner).lookup id

/-- Resolve an explicit method prefix or a protected actual in the
caller before entering the callee's lexical scope. -/
private def receiverFor (context : EvaluationContext) (declaration : DeclId)
    (origin : Origin) : EvalM Receiver := do
  if let some localObject := context.handles.lookup declaration then return localObject
  if let some parent := context.receiver then
    let child := parent.child declaration
    if (← get).members.contains child then return child
  let some object := findObject context.design context.owner declaration
    | errorAt origin .invalidBinding "protected receiver is not elaborated"
  let receiver : Receiver := {root := object.index}
  unless (← get).members.contains receiver do
    errorAt origin .unsupported "protected receiver needs runtime resources"
  return receiver

/-- An unqualified helper inherits its caller's protected bindings. -/
private def methodFrame (context : EvaluationContext) (receiver : Option DeclId)
    (origin : Origin) : EvalM EvaluationContext := do
  let some declaration := receiver | return context
  return {context with receiver := some (← receiverFor context declaration origin)}

/-- Resolve a file through a file formal, local declaration, standard
stream or enclosing design object, in that order. -/
private def fileKey (context : EvaluationContext) (file : Expr) : EvalM Nat := do
  let some id := denotedObject file | errorAt file.origin .typeMismatch "expected a file object"
  if let some key := context.files.lookup id then return key
  if let some receiver := context.receiver then
    let field := receiver.child id
    if let some key := (← get).privateFiles.get? field then return key
    if let some key := (← get).temporaryFiles.get? field then return key
  match textIOName? context.design.program.behavior.library id with
  | some "input" => return 0
  | some "output" => return 1
  | _ =>
    let some obj := findObject context.design context.owner id
      | errorAt file.origin .invalidBinding "file object has not been elaborated"
    return objectHandle obj.index

/-- File reads and writes take effect immediately in this evaluation.
Only the caller of commitEffects may publish them to the simulator. -/
private def transfer (site : Origin) (operation : FileStore.Transfer α) : EvalM α := do
  let some store := (← get).files
    | errorAt site .unsupported "file operation requires file inputs during elaboration"
  let (value, files) ← operation.run store
  modify fun state => {state with files := some files}
  return value

/-- Bound recursion and loops in an elaboration-time expression. -/
private def tick (origin : Origin) : EvalM Unit := do
  let state ← get
  if state.fuel == 0 then liftM (errorAt origin .unsupported "elaboration evaluation exhausted its explicit resource bound")
  set {state with fuel := state.fuel - 1}

private def fail (origin : Origin) (message : String) : EvalM α := liftM (errorAt origin .unsupported message)

/-- A transient evaluation environment. The typed source library is immutable;
only values already elaborated in this lexical instance are substituted. -/
private def valueLibrary (context : EvaluationContext) : Library := Id.run do
  let mut library := context.design.program.behavior.library
  let mut current := some context.owner
  let mut seen : List DeclId := []
  for _ in [:context.design.instances.size+1] do
    let some id := current | break
    let some inst := context.design.instances[id.index]? | break
    for oid in inst.objects do
      if let some object := context.design.objects[oid.index]? then
        if !seen.contains object.declaration then
          seen := object.declaration :: seen
          if let some value := object.initial then
            if let some (.object source) := library.bindings[object.declaration.index]?.join then
              library := {library with bindings := library.bindings.set! object.declaration.index (some (.object {source with
                class_ := .constant
                initial := some {type := (library.subtypes[source.subtype.index]!).base, subtype := some source.subtype, term := .literal value}}))}
    current := inst.lexicalParent
  for (id,value) in context.locals do
    if let some (.object object) := library.bindings[id.index]?.join then
      library := {library with bindings := library.bindings.set! id.index (some (.object {object with
        class_ := .constant
        initial := some {type := (library.subtypes[object.subtype.index]!).base, term := .literal value}}))}
  return library

private def boolean (value : Value) (origin : Origin) : EvalM Bool :=
  match value with | .enumeration 0 => pure false | .enumeration 1 => pure true | _ => fail origin "expected boolean elaboration value"

/-- Use the saved array value's actual size. Static netlist lowering can
instead get the size from the declared constraint. -/
private def associationWidth (library : Library) (type : TypeId) (item : AggregateItem)
    (saved : Option Value) : Result Nat := do
  if item.value.type != type then return 1
  if let some (.array values) := saved then return values.length
  let some subtype := attributeSubtype library (.value item.value)
    | errorAt item.value.origin .invalidCore "missing array association subtype"
  let .array [some range] := subtype.constraint
    | errorAt item.value.origin .unsupported "static lowering needs a constrained array association"
  let some length := rangeLength library range
    | errorAt item.value.origin .unsupported "static lowering needs an array association length"
  return length

/-- An aggregate with several choices requires locally static indices.
The single dynamic range case is handled using the aggregate bounds. -/
private def choicePositions (library : Library) (choice : Choice) (bounds : Bounds)
    (origin : Origin) : Result (Int × Int × Nat) := do
  let (start, direction, size) ← match choice with
    | .value v => pure (v, Direction.to, 1)
    | .range r => do
      let some n := rangeLength library r | errorAt origin .typeMismatch "nonstatic choice range"
      pure (r.left, r.direction, n)
    | _ => errorAt origin .invalidCore "invalid array choice"
  let some first := staticValue library start >>= rank?
    | errorAt origin .typeMismatch "nonstatic aggregate choice"
  let some left := rank? bounds.left | errorAt origin .invalidCore "non-discrete aggregate index"
  let offset := if bounds.direction == .to then first - left else left - first
  return (offset, if bounds.direction == direction then 1 else -1, size)

/-- Map positions to associations. One vector association covers a whole
sequence, while a scalar expression runs separately for each position. -/
def aggregateOrder (library : Library) (type : TypeId) (items : List AggregateItem) (indices : List Bounds)
    (limit : Nat) (origin : Origin) (saved : Array (Option Value) := #[]) : Result (Array Nat) := do
  let some lengths := indices.mapM Bounds.length | errorAt origin .invalidCore "invalid aggregate bounds"
  let some count := lengths.head? | errorAt origin .unsupported "array aggregate has no bounds"
  if count > limit || lengths.foldl (· * ·) 1 > limit then
    errorAt origin .unsupported "aggregate exceeds the element limit"
  if let [item] := items then
    if item.choices.length == 1 then
      if item.value.type != type then return Array.replicate count 0
      if (← associationWidth library type item saved[0]?.join) != count then
        errorAt item.value.origin .typeMismatch "array association length differs from its choice"
      return #[0]
  let mut order := Array.replicate count items.length
  let mut fallback := none
  let mut pos := 0
  for item in items, i in [:items.length] do
    let width ← associationWidth library type item saved[i]?.join
    if item.choices.isEmpty then
      if pos + width > count then errorAt origin .typeMismatch "too many positional elements"
      for j in [pos:pos+width] do order := order.set! j i
      pos := pos + width
    for choice in item.choices do
      if choice == .others then
        fallback := some i
        continue
      let (start, step, size) ← choicePositions library choice indices.head! origin
      if item.value.type == type && size != width then
        errorAt item.value.origin .typeMismatch "array association length differs from its choice"
      for j in [:size] do
        let offset := start + step * j
        if offset < 0 || offset.toNat ≥ count then errorAt origin .typeMismatch "choice outside aggregate"
        if order[offset.toNat]! != items.length then errorAt origin .typeMismatch "overlapping choices"
        order := order.set! offset.toNat i
  let entries := items.toArray
  let mut plan := #[]
  for slot in order do
    let i := if slot == items.length then fallback.getD items.length else slot
    if i == items.length then errorAt origin .typeMismatch "uncovered aggregate position"
    if entries[i]!.value.type != type || plan.back? != some i then plan := plan.push i
  return plan

/-- Only subaggregates and same-type slice associations share flat
storage. A nested array of a distinct element type stays intact. -/
def assembleArray (type : TypeId) (dimensions : Nat) (items : Array AggregateItem)
    (order : Array Nat) (values : List Value) (origin : Origin) : Result Value := do
  let mut result := #[]
  for i in order, value in values do
    if dimensions > 1 || items[i]!.value.type == type then
      let .array row := value | errorAt origin .invalidCore "expected a subaggregate"
      result := result ++ row.toArray
    else result := result.push value
  return .array result.toList

/-- Read sequence associations once, including empty sequences. A positional
aggregate without an enclosing constraint starts at the index subtype's
left endpoint. The remaining scalar associations run in element order. -/
def arrayAssociations {m : Type → Type} [Monad m] [MonadLiftT Result m] {α : Type}
    (library : Library) (expr : Expr) (items : List AggregateItem) (indices : List Bounds)
    (limit : Nat) (read : Nat → m α) (contents : α → Value) (indexBounds : SubtypeId → m Bounds) :
    m (Array Nat × List α × List Bounds) := do
  let mut saved := #[]
  let mut size := 0
  for item in items, i in [:items.length] do
    if item.value.type == expr.type then
      let value ← read i
      let .array values := contents value | errorAt item.value.origin .invalidCore "expected a vector association"
      size := size + values.length
      saved := saved.push (some value)
    else
      size := size + 1
      saved := saved.push none
  let mut ranges := indices
  if ranges.isEmpty then
    let .array [index] _ := library.types[expr.type.index]!.shape
      | errorAt expr.origin .invalidCore "missing array aggregate constraint"
    let range ← indexBounds index
    ranges := [← liftM (concatenationBounds range size [] expr.origin)]
  let order ← liftM (aggregateOrder library expr.type items ranges limit expr.origin (saved.map (·.map contents)))
  let values ← order.toList.mapM fun i => match saved[i]?.join with
    | some value => pure value
    | none => read i
  return (order, values, ranges)

/-- Elaboration needs only the values. Simulation also keeps the subtype
of each evaluated association when inferring open element constraints. -/
def arrayAggregate {m : Type → Type} [Monad m] [MonadLiftT Result m]
    (library : Library) (expr : Expr) (items : List AggregateItem) (indices : List Bounds)
    (limit : Nat) (read : Nat → m Value) (indexBounds : SubtypeId → m Bounds) :
    m (Value × List Bounds) := do
  let (order, values, ranges) ← arrayAssociations library expr items indices limit read id indexBounds
  let value ← liftM (assembleArray expr.type ranges.length items.toArray order values expr.origin)
  return (value, ranges)

/-- A matrix shape is a list of lengths. Positional assignment and
conversion require equality on every axis. Only equality comparison
also treats two null matrices as comparable across different shapes. -/
def matchingDimensions (left right : List Bounds) (compareNull := false) : Bool :=
  let a := left.map (·.length)
  let b := right.map (·.length)
  a == b || (compareNull && a.contains (some 0) && b.contains (some 0))

/-- A flat value cannot distinguish a 2 by 3 matrix from a 3 by 2 matrix.
Check every constrained matrix, including fields nested inside records
or arrays. Vector lengths are also visible in the values themselves. -/
partial def SubtypeInstance.checkDimensions (target : SubtypeInstance)
    (indices : List Bounds) (components : List SubtypeInstance) (origin : Origin) : Result Unit := do
  if target.indices.length > 1 then
    if indices.isEmpty then errorAt origin .unsupported "missing source array dimensions"
    unless matchingDimensions target.indices indices do
      errorAt origin .typeMismatch "array dimensions do not match target lengths"
  for child in target.components, actual in components do
    child.checkDimensions actual.indices actual.components origin

/-- Arithmetic package selected by the callable's declaration scope. -/
inductive ArithmeticPackage where
  | fixed | floating
  deriving BEq

/-- Return the evaluator and the generic values of this particular instance. -/
def arithmeticSettings (library : Library) (id : DeclId) :
    Option (ArithmeticPackage × List Expr) := do
  -- CLASSFP returns a package-local enumeration. Its predefined
  -- equality compares literals, not the bits of a floating-point word.
  guard (!(← library.names.declarations[id.index]?).predefined)
  ((Fixed.settings library id).map (ArithmeticPackage.fixed, ·)).orElse fun _ =>
    (Floating.settings library id).map (ArithmeticPackage.floating, ·)

/-- Package names are also used as prefixes on package diagnostics. -/
def ArithmeticPackage.name : ArithmeticPackage → String
  | .fixed => "fixed_generic_pkg"
  | .floating => "float_generic_pkg"

/-- Share the package dispatch between elaboration and process execution. -/
def ArithmeticPackage.evaluate (pkg : ArithmeticPackage) (library : Library) (op : String)
    (result : TypeId) (args : List Fixed.Input) (generics : List Value) : Except String Fixed.Output :=
  match pkg with
  | .fixed => Fixed.evaluate library op result args generics
  | .floating => Floating.evaluate library op result args generics

/-- Fixed and floating arrays both derive their interpretation from the actual indices. -/
def needsBounds (library : Library) (type : TypeId) : Bool :=
  (Fixed.signed? library type).isSome || Floating.isFloat library type

/-- Preserve the actual bounds of fixed and floating operands across evaluation. -/
def arithmeticInput (library : Library) (type : TypeId) (value : Value) (indices : List Bounds)
    (origin : Origin) : Result Fixed.Input := do
  if !needsBounds library type then return {type, value}
  let [range] := indices | errorAt origin .typeMismatch "numeric operand requires bounds"
  let (some hi, some lo) := (rank? range.left, rank? range.right)
    | errorAt origin .typeMismatch "invalid numeric bounds"
  if range.direction == .to then return {type, value, ascendingLeft := some hi}
  return {type, value, format := some ⟨hi, lo⟩}

/-- Arithmetic functions also return ordinary integer vectors and one-based strings. -/
def arithmeticIndices (result : TypeId) (out : Fixed.Output) : List Bounds :=
  match out.format, out.value with
  | some f, _ => [{left := .number (Rat.ofInt f.hi), right := .number (Rat.ofInt f.lo),
                   direction := .downto}]
  | none, .array xs =>
    if let some start := out.ascendingLeft then
      [{left := .number (Rat.ofInt start), right := .number (Rat.ofInt (start + xs.length - 1)),
        direction := .to}]
    else if result == Builtin.string then [{left := .number 1, right := .number xs.length, direction := .to}]
    else [numericBounds "" xs.length]
  | _, _ => []

private inductive Flow where
  | normal | procedureReturn | return_ (expression : Expr) | next_ (loop : ScopeId) | exit_ (loop : ScopeId)
  deriving Inhabited

/-- Reuse an elaborated subtype only in its declaring region, lexical
descendants or users of its library package. -/
private def cachedBounds (context : EvaluationContext) (sid : SubtypeId) :
    Option SubtypeInstance := Id.run do
  let design := context.design
  if let some decl := design.program.behavior.library.subtypes[sid.index]?.bind (·.declaration) then
    if let some localType := context.arrays.lookup decl then return some localType
  if design.subtypeBounds.isEmpty then return none
  let mut owner := some context.owner
  for _ in [:design.instances.size] do
    let some id := owner | break
    if let some saved := design.subtypeBounds[(id.index, sid.index)]? then return some saved
    owner := design.instances[id.index]?.bind (·.lexicalParent)
  let lib := design.program.behavior.library
  let some id := lib.subtypes[sid.index]?.bind (·.declaration) | return none
  let some decl := lib.names.declarations[id.index]? | return none
  let some root := design.instances[design.root.index]? | return none
  if root.libraryPackages.any (·.1 == decl.scope) then
    return design.subtypeBounds[(design.root.index, sid.index)]?
  return none

/-- The runtime compiler shares named constraints with elaboration. Anonymous
indications still run once per object or call, in the owning frame. -/
def instanceSubtype? (design : Design) (owner : InstanceId) (sid : SubtypeId) :
    Option SubtypeInstance :=
  cachedBounds {design, owner} sid

/-- Only declarations with their own bounds or component constraints need
a saved shape. An open index still obtains its range from an actual. -/
def declaresBounds (library : Library) (sid : SubtypeId) : Bool := Id.run do
  let some source := library.subtypes[sid.index]? | return false
  match source.constraint with
  | .array ranges => return ranges.all Option.isSome
  | .scalar _ | .record _ => return true
  | .none => return library.types[source.base.index]?.any fun t => t.shape matches .record _

mutual
private partial def eval (context : EvaluationContext) (expression : Expr) : EvalM Value := do
  tick expression.origin
  let result ← evalRaw context expression
  match Binary64.typed context.design.program.behavior.library expression.type result with
  | .ok value => return value
  | .error message => errorAt expression.origin .invalidLiteral message

/-- Enforce the constraint at the point where a value changes subtype.
A later assignment to a wider subtype must not hide an invalid intermediate
value. The bounds can depend on generics or on the current invocation. -/
private partial def checkedScalar (context : EvaluationContext) (sid : SubtypeId)
    (value : Value) (origin : Origin) : EvalM Value := do
  let subtype ← Behavior.subtype (valueLibrary context) sid
  if let .scalar constraint := subtype.constraint then
    let range ← match (cachedBounds context sid).bind (·.scalarRange) with
      | some cached => pure cached
      | none => bounds context constraint
    unless ScalarInterval.contains ⟨range.left, range.right, range.direction⟩ value do
      errorAt origin .typeMismatch "value outside scalar subtype during elaboration"
  return value

/-- Allocate only after validating the initializer and both constraints.
The designated object keeps its array bounds across calls and assignments. -/
private partial def allocateVariable (context : EvaluationContext) (expr : Expr)
    (sid : SubtypeId) (initial : Option Expr) : EvalM Value := do
  let library := valueLibrary context
  let .access target := library.types[expr.type.index]!.shape
    | errorAt expr.origin .invalidCore "allocator without an access type"
  let inferred ← initial.mapM (expressionSubtype context)
  let subtype ← concrete context sid inferred
  let value ← if let some init := initial then eval context init else do
    let some value ← defaultValue context subtype
      | errorAt expr.origin .typeMismatch "allocator requires a definite subtype"
    pure value
  let required ← concrete context target (some subtype)
  let depth := context.design.limits.maxDepth
  liftM (checkDesignatedValue library depth subtype value expr.origin)
  liftM (checkDesignatedValue library depth required value expr.origin)
  let address := (← get).heap.size
  modify fun state => {state with heap := state.heap.push (some ⟨subtype, value⟩)}
  return .pointer address

/-- Look up a designated variable in the current evaluation only. -/
private partial def dereference (context : EvaluationContext) (access : Expr)
    (origin : Origin) : EvalM (Nat × DesignatedVariable) := do
  let pointer ← eval context access
  liftM (designatedVariable (← get).heap pointer origin)

/-- Enforce constraints on intermediate composite values before a caller
can discard the shape, for example by comparing a function result. -/
private partial def checkedComposite (context : EvaluationContext) (expression inner : Expr)
    (sid : SubtypeId) : EvalM Value := do
  let library := context.design.program.behavior.library
  let target ← concrete context sid none
  let source ← previewSubtype context inner
  target.checkDimensions source.indices source.components expression.origin
  let value ← eval context inner
  let value := if expression.term matches .convert .. then
      convertValue library expression.type value else value
  let concrete := target.fromActual source
  unless concrete.needsBounds library || valueInSubtype library 1024 concrete value do
    errorAt expression.origin .typeMismatch "value violates its declared subtype"
  return value

/-- Predefined array operations may need index metadata in addition to
values. Only the search functions use the actual's left index. -/
private partial def primitiveValue (context : EvaluationContext) (expression : Expr)
    (id : DeclId) (op : String) (args : List Expr) (values : List Value) : EvalM Value := do
  let library := valueLibrary context
  if op == "&" then
    let some result := concatenate expression.type args values
      | fail expression.origin "invalid concatenation operands"
    return result
  if MathReal.owns library id then
    let first :: _ := args | fail expression.origin "missing real operand"
    match MathReal.evaluate op first.type values with
    | .error message => fail expression.origin message
    | .ok out =>
      if let some message := out.message then fail expression.origin message
      return .number out.value
  let domain := operationDomain args expression.type
  if isExtremum op && library.names.declarations[id.index]!.predefined then
    if let [.array []] := values then
      let some (sid, attr) := extremumIdentity? library op domain
        | fail expression.origin "missing array element subtype"
      return ← attributeValue context expression (.subtype sid) attr []
    let some result := evalOperation library op domain expression.type values
      | fail expression.origin "invalid predefined extremum"
    return result
  if Numeric.handles op domain expression.type then
    let mut bounds := none
    if ["find_leftmost", "find_rightmost"].contains op then
      if let some arg := args.head? then
        if let some range := (← expressionSubtype context arg).indices.head? then
          if let some left := rank? range.left then
            bounds := some ({left, ascending := range.direction == .to} : Numeric.Indexing)
    match Numeric.evaluate op domain expression.type values bounds with
    | .ok outcome =>
      if outcome.kind != .warning then
        fail expression.origin (outcome.message.getD "numeric evaluation error")
      return outcome.value
    | .error message => fail expression.origin s!"{Numeric.packageName domain expression.type}.{op}: {message}"
  let some result := evalPredefined library op domain expression.type values
    | fail expression.origin "history-dependent or invalid operation in elaboration expression"
  return result

/-- Execute a call using its selected declaration. A user function returns
a frame in which its result expression must be evaluated. -/
private partial def callValue (context : EvaluationContext) (expression : Expr)
    (callee : Callee) (args : List Expr) : EvalM Value := do
  let library := valueLibrary context
  if let .declaration id := callee then
    if library.index.implicitOperators.any (fun op => op.declaration == id && op.layout == .endfile) then
      let [file] := args | errorAt expression.origin .invalidCore "invalid ENDFILE profile"
      let key ← fileKey context file
      return boolValue (← transfer expression.origin (FileStore.atEnd key expression.origin))
    if let some result ← arithmeticCall context expression id args then return result.value
  let values ← args.mapM (eval context)
  match callee with
  | .primitive op =>
    let some result := evalPredefined library op (args.head?.map (·.type) |>.getD expression.type) expression.type values
      | fail expression.origin "predefined operation has no elaboration-time value"
    return result
  | .declaration id =>
    let .callable callable ← Behavior.binding library id | fail expression.origin "callee is not a function"
    if let some op := callable.primitive then
      return ← primitiveValue context expression id op args values
    -- Elaboration precedes the first simulation cycle. Only STANDARD.NOW
    -- has this special value. Ordinary calls read the current snapshot.
    if isNow library id then return .number 0
    if textIOName? library id == some "justify" then
      let [value, side, width] := values | fail expression.origin "invalid JUSTIFY profile"
      let text ← TextFields.lineText value expression.origin
      let limit := context.design.limits.maxLineLength
      return TextFields.characters (← TextFields.justify text side width limit expression.origin)
    -- A protected method selects its receiver after evaluating the actuals.
    let (result, frame) ← functionResult context id args values expression.origin expression.receiver
    eval frame result

/-- Scalar attribute arguments are values. Array attributes optionally
select a dimension and use the actual bounds of the prefix. -/
private partial def attributeValue (context : EvaluationContext) (expression : Expr)
    (base : AttributePrefix) (name : String) (args : List Expr) : EvalM Value := do
  let library := valueLibrary context
  if scalarArgumentAttribute name then
    let [arg] := args | fail expression.origin "expected one scalar attribute argument"
    let .subtype sid := base | fail expression.origin "expected a scalar subtype prefix"
    let prefixType ← concrete context sid none
    let range := prefixType.scalarRange.map fun r => ScalarInterval.mk r.left r.right r.direction
    let argValue ← eval context arg
    let some result := scalarAttribute library prefixType.type.template range name argValue
      | fail expression.origin s!"invalid {name} argument or result for prefix subtype"
    return result
  let subtype ← match base with
    | .value value => expressionSubtype context value
    | .subtype sid => concrete context sid none
  let dimension ← match args with
    | [] => pure 0
    | [arg] =>
      let some value := rank? (← eval context arg) | fail expression.origin "invalid attribute dimension"
      if value < 1 then fail expression.origin "attribute dimension must be positive"
      pure (value.toNat-1)
    | _ => fail expression.origin "invalid attribute arguments"
  let bounds ← match subtype.scalarRange with
    | some bounds => pure bounds
    | none => match subtype.indices[dimension]? with
      | some bounds => pure bounds
      | none =>
        if name == "length" then
          if let .value value := base then
            if let .array values ← eval context value then return .number (Rat.ofInt values.length)
        fail expression.origin "attribute prefix has no elaborated bounds"
  if name == "left" then return bounds.left
  if name == "right" then return bounds.right
  if name == "high" then return if bounds.direction == .to then bounds.right else bounds.left
  if name == "low" then return if bounds.direction == .to then bounds.left else bounds.right
  if name == "ascending" then return boolValue (bounds.direction == .to)
  if name == "length" then
    let some length := bounds.length | fail expression.origin "invalid discrete bounds"
    return .number (Rat.ofInt length)
  fail expression.origin "attribute cannot be evaluated during elaboration"

/-- Child expressions pass through eval so each scalar operation rounds
before the next one consumes its result. -/
private partial def evalRaw (context : EvaluationContext) (expression : Expr) : EvalM Value := do
  let library := valueLibrary context
  if library.types[expression.type.index]!.shape matches .array .. | .record .. then
    match expression.term with
    | .arrayView _ inner | .checkSubtype _ inner | .convert _ inner | .qualify _ inner =>
      let sid := expression.subtype.getD library.types[expression.type.index]!.firstSubtype
      return ← checkedComposite context expression inner sid
    | _ => pure ()
  if let some value := staticValue library expression then return value
  match expression.term with
  | .literal v => return v
  | .nameOf id full => return NameAttributes.render context.design context.owner id full
  | .reference id =>
    if let some (_,value) := context.locals.find? (fun (key,_) => key == id) then return value
    if let some field ← member? context id then return field.value
    if let some oid := findObject context.design context.owner id then
      if let some value := context.design.objects[oid.index]!.initial then return value
    if let some (.object object) := library.bindings[id.index]?.join then
      if object.class_ == .constant then
        if let some value := object.initial then return ← eval context value
    fail expression.origin "object has no elaboration-time value"
  | .call callee args =>
    callValue context expression callee args
  | .arrayView _ value => eval context value
  | .checkSubtype sid value | .qualify sid value =>
    checkedScalar context sid (← eval context value) expression.origin
  | .convert target value =>
    let converted := convertValue library target (← eval context value)
    let some sid := expression.subtype | return converted
    checkedScalar context sid converted expression.origin
  | .aggregate items =>
    match (library.types[expression.type.index]!).shape with
    | .record _ => return .record (← items.mapM (fun item => eval context item.value))
    | .array .. =>
      let sid := expression.subtype.getD library.types[expression.type.index]!.firstSubtype
      let subtype ← concrete context sid none
      let entries := items.toArray
      let read := fun (i : Nat) => eval context entries[i]!.value
      let indexBounds := fun (index : SubtypeId) => do
        let some range := (← concrete context index none).scalarRange
          | fail expression.origin "aggregate index subtype has no bounds"
        pure range
      let result ← arrayAggregate library expression items subtype.indices
        context.design.limits.maxLeaves read indexBounds
      return result.1
    | _ => fail expression.origin "unsupported elaboration aggregate"
  | .field .. | .index .. | .slice .. =>
    let (parent, step) ← selection context expression
    liftM <| step.select (← eval context parent) expression.origin
  | .attribute_ base name args =>
    attributeValue context expression base name args
  | .allocate sid initial => allocateVariable context expression sid initial
  | .dereference access => return (← dereference context access expression.origin).2.value

/-- Resolve one selection against the bounds of this activation. Reads
and writes use the same positions as a running simulation process. -/
private partial def selection (context : EvaluationContext) (expr : Expr) :
    EvalM (Expr × SelectionStep) := do
  let origin := expr.origin
  match expr.term with
  | .field parent id =>
    let library := context.design.program.behavior.library
    return (parent, ← SelectionStep.recordField library parent.type id origin)
  | .slice parent range =>
    let [source] := (← expressionSubtype context parent).indices
      | fail origin "missing slice source bounds"
    return (parent, ← SelectionStep.span source (← bounds context range) origin)
  | .index parent indices =>
    let source ← expressionSubtype context parent
    let values ← indices.mapM fun index => do return (← eval context index, index.origin)
    return (parent, ← SelectionStep.index source.indices values origin)
  | _ => fail origin "expected a record field, array element or slice"

/-- Capture the root and all target indices before changing the first
variable. Access values keep their designated identity across calls. -/
private partial def localTarget (context : EvaluationContext) (target : Expr) :
    EvalM LocalTarget := do
  let mut root := target
  let mut steps := []
  for _ in [:1024] do
    match root.term with
    | .reference id =>
      if let some owner := context.receiver then
        if (← member? context id).isSome then return (.member owner id, steps)
      unless context.locals.any (·.1 == id) do
        fail target.origin "elaboration function cannot modify an external object"
      return (.slot id, steps)
    | .dereference pointer =>
      let (address, _) ← dereference context pointer root.origin
      return (.cell address, steps)
    | .arrayView _ value | .checkSubtype _ value => root := value
    | _ =>
      let (parent, step) ← selection context root
      root := parent
      steps := step :: steps
  fail target.origin "elaboration target exceeds selection depth limit"

/-- Read a saved target without evaluating its indices again. -/
private partial def localValue (context : EvaluationContext) (target : LocalTarget)
    (origin : Origin) : EvalM Value := do
  let value ← match target.1 with
    | .slot id => do
      let some value := context.locals.lookup id | fail origin "missing local variable"
      pure value
    | .member owner id => do
      let some field := (← receiverFields owner).lookup id
        | errorAt origin .invalidCore "missing protected member"
      pure field.value
    | .cell address => do
      let (_, cell) ← designatedVariable (← get).heap (.pointer address) origin
      pure cell.value
  liftM (target.2.foldlM (fun v step => step.select v origin) value)

/-- Write one saved destination. Heap updates are visible through aliases
while frame updates stay local to the current invocation. -/
private partial def storePart (context : EvaluationContext) (target : LocalTarget)
    (part : Value) (origin : Origin) : EvalM EvaluationContext := do
  let library := valueLibrary context
  match target.1 with
  | .slot id =>
    let some old := context.locals.lookup id | fail origin "missing local variable"
    let updated ← SelectionStep.update origin part target.2 old
    if let .object obj ← Behavior.binding library id then
      discard (checkedScalar context obj.subtype updated origin)
    return {context with locals := (id, updated) :: context.locals.filter (·.1 != id)}
  | .member owner id =>
    let fields ← receiverFields owner
    let some field := fields.lookup id | errorAt origin .invalidCore "missing protected member"
    let value ← SelectionStep.update origin part target.2 field.value
    liftM (checkDesignatedValue library context.design.limits.maxDepth field.subtype value origin)
    let updated := fields.map fun (key, previous) =>
      (key, if key == id then {previous with value} else previous)
    modify fun state => {state with members := state.members.insert owner updated}
    return context
  | .cell address =>
    let (_, cell) ← designatedVariable (← get).heap (.pointer address) origin
    let value ← SelectionStep.update origin part target.2 cell.value
    liftM (checkDesignatedValue library context.design.limits.maxDepth cell.subtype value origin)
    modify fun state => {state with heap := state.heap.set! address (some {cell with value})}
    return context

/-- Distribute the complete right-hand side once. Rebuild each root from
its latest value so disjoint destinations in one aggregate retain all writes. -/
private partial def storeLocal (context : EvaluationContext) (target : Expr)
    (targets : List LocalTarget) (value : Value) : EvalM EvaluationContext := do
  let parts ← distribute (valueLibrary context) target value
  unless parts.length == targets.length do fail target.origin "aggregate target length mismatch"
  let mut frame := context
  for dest in targets, part in parts do
    frame ← storePart frame dest part target.origin
  return frame

/-- DEALLOCATE releases the designated object and sets the actual to
null. Other access values retain their old, now invalid, address. -/
private partial def disposeVariable (context : EvaluationContext) (args : List Expr)
    (origin : Origin) : EvalM EvaluationContext := do
  let [arg] := args | errorAt origin .invalidCore "invalid DEALLOCATE profile"
  let target ← localTarget context arg
  let pointer ← localValue context target origin
  if pointer == .null_ then return context
  let (address, _) ← designatedVariable (← get).heap pointer origin
  modify fun state => {state with heap := state.heap.set! address none}
  storePart context target .null_ origin

/-- Initialize one private declaration in the receiver's lexical scope.
Open array constants take their bounds from the initializing expression. -/
private partial def initialField (context : EvaluationContext) (field : Semantic.Object)
    (origin : Origin) : EvalM DesignatedVariable := do
  let library := context.design.program.behavior.library
  let source ← Behavior.subtype library field.subtype
  let inferred ← match source.constraint with
    | .array ranges => if ranges.any Option.isNone then
        field.initial.mapM (expressionSubtype context) else pure none
    | _ => pure none
  let subtype ← concrete context field.subtype inferred
  let value ← if let some expr := field.initial then eval context expr else do
    let some value ← defaultValue context subtype
      | errorAt origin .typeMismatch "protected field requires definite bounds or an initializer"
    pure value
  liftM (checkDesignatedValue library context.design.limits.maxDepth subtype value origin)
  return ⟨subtype, value⟩

/-- Local connections reserve temporary object slots beyond every object
that already exists. They are closed before any future object gets a slot. -/
private partial def temporaryFile (context : EvaluationContext) : EvalM Nat := do
  let key := objectHandle (context.design.objects.size + (← get).localFiles.length)
  modify fun s => {s with localFiles := key :: s.localFiles}
  return key

/-- A private file belongs to the receiver that declared it. Static
receivers retain both the connection identity and the external cursor. -/
private partial def privateFile (context : EvaluationContext) (field : Receiver)
    (opening : Option FileOpening) : EvalM Unit := do
  let temporary := field.root >= context.design.objects.size
  let key ← if temporary then temporaryFile context else pure (privateHandle (← get).privateFiles.size)
  openDeclaration context key opening
  if temporary then
    modify fun s => {s with temporaryFiles := s.temporaryFiles.insert field key}
  else
    modify fun s => {s with privateFiles := s.privateFiles.insert field key}

/-- Build private fields in declaration order. If the caller chose to
supply records at simulation time, defer a tree containing files. -/
private partial def prepareMembers (context : EvaluationContext) :
    Nat → Receiver → ScopeId → EvalM Bool
  | 0, _, _ => fail {} "protected object nesting exceeds the elaboration limit"
  | fuel + 1, receiver, scope => do
    let active := {context with receiver := some receiver}
    let lib := context.design.program.behavior.library
    modify fun s => {s with members := s.members.insert receiver []}
    for id in lib.names.scopes[scope.index]!.declarations do
      let some (.object field) := lib.bindings[id.index]?.join | continue
      if field.class_ == .file then
        if (← get).files.isNone then return false
        privateFile active (receiver.child id) field.opening
        continue
      let origin := lib.names.declarations[id.index]!.origin
      tick origin
      let base := lib.subtypes[field.subtype.index]!.base
      if let .protected_ _ body := lib.types[base.index]!.shape then
        unless ← prepareMembers active fuel (receiver.child id) body do return false
      else
        let value ← initialField active field origin
        let previous ← receiverFields receiver
        modify fun s => {s with members := s.members.insert receiver ((id, value) :: previous)}
    return true

/-- Each declaration in a subprogram activation gets its own identity.
Recursive calls must not reset an outer activation's private variables. -/
private partial def localReceiver (frame : EvaluationContext) (id : DeclId) (scope : ScopeId) :
    EvalM EvaluationContext := do
  let receiver : Receiver := {root := frame.design.objects.size + (← get).temporary}
  modify fun s => {s with temporary := s.temporary + 1}
  unless ← prepareMembers frame frame.design.limits.maxDepth receiver scope do
    let origin := frame.design.program.behavior.library.names.declarations[id.index]!.origin
    fail origin "local protected receiver needs runtime resources"
  return {frame with handles := (id, receiver) :: frame.handles}

/-- The nearest enclosing invocation supplies lexical variables. A recursive
call must never inherit its own earlier formal or local declarations. -/
private partial def captured (context : EvaluationContext) (body : Behavior.Body) :
    EvaluationContext := Id.run do
  let env := context.design.program.behavior.library.names
  let mut scopes := []
  let mut next := env.scopes[body.scope.index]!.parent
  for _ in [:env.scopes.size] do
    let some scope := next | break
    scopes := scope :: scopes
    next := env.scopes[scope.index]!.parent
  let visible := fun (id : DeclId) => scopes.contains env.declarations[id.index]!.scope
  return {context with
    depth := context.depth + 1
    handles := context.handles.filter (fun pair => visible pair.1)
    files := context.files.filter (fun pair => visible pair.1)
    locals := context.locals.filter (fun pair => visible pair.1)
    arrays := context.arrays.filter (fun pair => visible pair.1)}

/-- A file declaration with no open information starts closed. -/
private partial def openDeclaration (context : EvaluationContext) (key : Nat)
    (opening : Option FileOpening) : EvalM Unit := do
  let some info := opening | return
  let mode ← eval context info.mode
  let name ← eval context info.name
  let site := info.name.origin
  discard (transfer site (FileStore.connect key name mode site true))

/-- Each activation owns a separate file cursor. Passing it to a
procedure borrows that cursor without opening another connection. -/
private partial def localFile (context : EvaluationContext) (id : DeclId)
    (object : Semantic.Object) : EvalM EvaluationContext := do
  let key ← temporaryFile context
  openDeclaration context key object.opening
  return {context with files := (id, key) :: context.files}

/-- Elaborate local type declarations before their uses and retain each
object's concrete bounds. Looking up an attribute such as LENGTH must
not call an impure bound function a second time. -/
private partial def enterLocal (frame : EvaluationContext) (id : DeclId) :
    EvalM EvaluationContext := do
  -- Value folding presents bound parameters as constants. Inspect the
  -- original declaration here so we never reinitialize a parameter.
  let library := frame.design.program.behavior.library
  let binding := library.bindings[id.index]?.join
  if let some (.subtype sid) := binding then
    if declaresBounds library sid then
      let subtype ← concrete frame sid none
      return {frame with arrays := (id, subtype) :: frame.arrays}
    return frame
  let some (.object object) := binding | return frame
  if object.class_ == .parameter then return frame
  if object.class_ == .file then return ← localFile frame id object
  let base := library.subtypes[object.subtype.index]!.base
  if let .protected_ _ scope := library.types[base.index]!.shape then
    return ← localReceiver frame id scope
  let template ← concrete frame object.subtype none
  let subtype ← if template.needsBounds library then do
      let some initial := object.initial | pure template
      pure (template.fromActual (← previewSubtype frame initial))
    else pure template
  let value ← if let some initial := object.initial then
      pure (some (← eval frame initial))
    else defaultValue frame subtype
  let some value := value | return frame
  let arrays := if subtype.components.isEmpty then frame.arrays else (id, subtype) :: frame.arrays
  return {frame with locals := (id, value) :: frame.locals, arrays}

/-- Bind the formal declaration IDs from the body and initialize local
objects in lexical order. The caller supplies the input values and bounds. -/
private partial def callFrame (caller active : EvaluationContext) (body : Behavior.Body)
    (signature : Callable) (args : List Expr) (values : List Argument) : EvalM EvaluationContext := do
  let library := active.design.program.behavior.library
  let mut frame := captured active body
  for formal in signature.parameters, value in values, actual in args do
    if let some key := formal.declaration then
      if let .file handle := value then
        frame := {frame with files := (key, handle) :: frame.files}
        continue
      if let .borrowed receiver := value then
        frame := {frame with handles := (key, receiver) :: frame.handles}
        continue
      let .data value := value | fail actual.origin "invalid formal parameter"
      discard (checkedScalar frame formal.subtype value actual.origin)
      frame := {frame with locals := (key, value) :: frame.locals}
      if value matches .array _ | .record _ then
        let inferred ← previewSubtype caller actual
        let subtype ← concrete frame formal.subtype (some inferred)
        subtype.checkDimensions inferred.indices inferred.components actual.origin
        unless subtype.needsBounds library || valueInSubtype library 1024 subtype value do
          errorAt actual.origin .typeMismatch "argument violates its declared subtype"
        frame := {frame with arrays := (key, subtype) :: frame.arrays}
  for id in library.names.scopes[body.scope.index]!.declarations do
    frame ← enterLocal frame id
  return frame

/-- Resolve the implementation once, with a shared nesting limit for
functions and procedures invoked by an initializer or resolver. -/
private partial def implementation (context : EvaluationContext) (id : DeclId)
    (origin : Origin) : EvalM (Behavior.Body × Callable) := do
  tick origin
  let program := context.design.program.behavior
  let some body := program.bodyFor? id | fail origin "subprogram body is unavailable during elaboration"
  let .subprogram bodyId := body.owner | fail origin "invalid subprogram body owner"
  let .callable signature ← Behavior.binding program.library bodyId | fail origin "subprogram has no profile"
  if context.depth ≥ context.design.limits.maxFunctionDepth then
    liftM (errorAt origin .executionLimit "elaboration function call depth exceeded")
  return (body, signature)

/-- Retain the frame at the return statement. An unconstrained result
can depend on the exact index ranges of the actual parameters. -/
private partial def functionResult (context : EvaluationContext) (id : DeclId)
    (args : List Expr) (values : List Value) (origin : Origin) (receiver : Option DeclId) :
    EvalM (Expr × EvaluationContext) := do
  let (body, signature) ← implementation context id origin
  let active ← methodFrame context receiver origin
  let frame ← callFrame context active body signature args (values.map Argument.data)
  let (flow, frame) ← execute frame body.statements
  let .return_ result := flow | fail origin "elaboration function completed without a return value"
  return (result, frame)

/-- OUT starts from the formal subtype's default value. Other modes read
the actual in the caller, including any inward conversion. -/
private partial def procedureInput (context : EvaluationContext) (formal : Formal)
    (actual : Expr) : EvalM Value := do
  if formal.mode != .out then return ← eval context actual
  let inferred ← expressionSubtype context actual
  let subtype ← concrete context formal.subtype (some inferred)
  let some value ← defaultValue context subtype | fail actual.origin "missing OUT default"
  return value

/-- Save each variable target before entry. A protected parameter
borrows its receiver directly and therefore has no copy-out step. -/
private partial def procedureArguments (context : EvaluationContext) (signature : Callable)
    (args : List Expr) (origin : Origin) :
    EvalM (List Argument × List (Expr × List LocalTarget × Expr)) := do
  let library := valueLibrary context
  let mut values : List Argument := []
  let mut writes := []
  for formal in signature.parameters, actual in args do
    if formal.class_ == .file then
      values := .file (← fileKey context actual) :: values
      continue
    unless [.constant, .variable].contains formal.class_ do
      fail origin "elaboration procedure requires a value parameter"
    let base := library.subtypes[formal.subtype.index]!.base
    if library.types[base.index]!.shape matches .protected_ .. then
      let some id := denotedObject actual | fail actual.origin "expected a protected object"
      values := .borrowed (← receiverFor context id actual.origin) :: values
      continue
    values := .data (← procedureInput context formal actual) :: values
    if formal.mode == .in_ then continue
    let some key := formal.declaration | fail origin "missing parameter declaration"
    let target := parameterDestination actual
    let paths ← (Behavior.destinations target).mapM (localTarget context)
    let subtype ← Behavior.subtype context.design.program.behavior.library formal.subtype
    let operand : Expr := {type := subtype.base, subtype := some formal.subtype, term := .reference key, origin}
    let output ← if let some converter := actual.copyOut then do
        let some converted := outputConversion? (valueLibrary context) converter operand target.type
          | fail origin "invalid output conversion"
        pure converted
      else pure operand
    writes := (target, paths, output) :: writes
  return (values.reverse, writes.reverse)

/-- The status overload returns an enumeration. The shorter FILE_OPEN
profile raises a diagnostic when the connection cannot be established. -/
private partial def openConnection (context : EvaluationContext) (status : Option Expr)
    (file name mode : Expr) (site : Origin) : EvalM EvaluationContext := do
  let target ← status.mapM (localTarget context)
  let key ← fileKey context file
  let externalName ← eval context name
  let kind ← eval context mode
  let result ← transfer site (FileStore.connect key externalName kind site target.isNone)
  let some dest := target | return context
  storePart context dest result site

/-- For an unconstrained element READ returns the whole record length
even if only the first part fits into the destination. -/
private partial def readRecord (context : EvaluationContext) (file dest : Expr)
    (length : Option Expr) (site : Origin) : EvalM EvaluationContext := do
  let library := valueLibrary context
  let .file sid := library.types[file.type.index]!.shape
    | errorAt site .invalidCore "READ requires a file"
  let target ← localTarget context dest
  let count ← length.mapM (localTarget context)
  let key ← fileKey context file
  let data ← transfer site (FileStore.read key site)
  let subtype ← concrete context sid none
  if let some size := count then
    unless valueHasType library context.design.limits.maxDepth subtype.type.template data do
      errorAt site .typeMismatch "wrong file element type"
    let .array items := data | errorAt site .typeMismatch "expected an array file element"
    let .array old ← localValue context target site | errorAt site .typeMismatch "expected an array target"
    let value := Value.array (items.take old.length ++ old.drop items.length)
    let frame ← storePart context target value site
    return ← storePart frame size (.number items.length) site
  liftM (checkDesignatedValue library context.design.limits.maxDepth subtype data site)
  storePart context target data site

/-- Dispatch only implicit operations of the declared file type. User
subprograms with the same spelling still execute their own bodies. -/
private partial def fileProcedure (context : EvaluationContext) (name : String)
    (args : List Expr) (site : Origin) : EvalM EvaluationContext := do
  match name, args with
  | "file_open", [f, n, k] => openConnection context none f n k site
  | "file_open", [s, f, n, k] => openConnection context (some s) f n k site
  | "read", f :: v :: more => readRecord context f v more.head? site
  | "write", [file, value] =>
    let key ← fileKey context file
    let data ← eval context value
    transfer site (FileStore.write key data site)
    return context
  | "file_close", [file] | "flush", [file] =>
    let key ← fileKey context file
    if name == "flush" then transfer site (FileStore.flush key site)
    else transfer site (modify fun store => {store with handles := store.handles.erase key})
    return context
  | _, _ => errorAt site .invalidCore "invalid file operation profile"

/-- A null LINE has no characters. A released address is an error. -/
private partial def lineText (pointer : Value) (site : Origin) : EvalM String := do
  if pointer == .null_ then return ""
  let (_, cell) ← designatedVariable (← get).heap pointer site
  liftM (TextFields.lineText cell.value site)

/-- Replace the allocation designated by LINE. An unread suffix keeps
the right bound and direction of the previous string. -/
private partial def replaceLine (context : EvaluationContext) (target : LocalTarget)
    (old : Value) (text : String) (site : Origin) (suffix := false) : EvalM EvaluationContext := do
  let sid := context.design.program.behavior.library.types[Builtin.string.index]!.firstSubtype
  let subtype ← concrete context sid none
  let mut range := textBounds text.length
  if old != .null_ then
    let (address, cell) ← designatedVariable (← get).heap old site
    if suffix && !text.isEmpty then
      if let [previous] := cell.subtype.indices then
        if let .number right := previous.right then
          let distance : Rat := text.length - 1
          let left := if previous.direction == .to then right - distance else right + distance
          range := {previous with left := .number left}
    modify fun s => {s with heap := s.heap.set! address none}
  let fresh := (← get).heap.size
  let cell := {subtype with indices := [range]}
  modify fun s => {s with heap := s.heap.push (some ⟨cell, TextFields.characters text⟩)}
  storePart context target (.pointer fresh) site

/-- READ starts with the formal subtype's default value. For vectors
the selected target supplies the width at this call site. -/
private partial def readDefault (context : EvaluationContext) (dest : LocalTarget)
    (value : Expr) : EvalM Value := do
  let type := context.design.program.behavior.library.types[value.type.index]!
  let element := match type.shape with
    | .array [_] sid => some sid
    | _ => none
  let subtype ← concrete context (element.getD type.firstSubtype) none
  let some initial ← defaultValue context subtype | fail value.origin "indefinite READ target"
  if element.isNone then return initial
  let .array items ← localValue context dest value.origin | fail value.origin "expected an array target"
  return .array (List.replicate items.length initial)

/-- Capture all destinations before field conversion. GOOD suppresses the
diagnostic and receives the conversion status instead. -/
private partial def consumeField (context : EvaluationContext) (name : String)
    (line value : Expr) (status : Option Expr) (origin : Origin) : EvalM EvaluationContext := do
  let buffer ← localTarget context line
  let dest ← localTarget context value
  let initial ← readDefault context dest value
  let flag ← status.mapM (localTarget context)
  let old ← localValue context buffer origin
  let type := context.design.program.behavior.library.types[value.type.index]!
  let field := TextFields.consume name value.type type.name initial (← lineText old origin)
  let mut frame ← storePart context dest field.value origin
  if let some rest := field.rest then frame ← replaceLine frame buffer old rest origin true
  if let some target := flag then return ← storePart frame target field.status origin
  if let some message := field.message then
    let severity := Value.enumeration (if field.failure then 3 else 2)
    let notice : EvaluationNotice := {
      origin, assertion := field.assertion, text := some (TextFields.characters message), severity}
    recordNotice context.design notice
  return frame

/-- TEXTIO field operations share their conversions and record transfers
with the process interpreter. Only the variable and heap bindings differ. -/
private partial def textProcedure (context : EvaluationContext) (name : String)
    (args : List Expr) (site : Origin) : EvalM EvaluationContext := do
  let limit := context.design.limits.maxLineLength
  match name, args with
  | "readline", [file, line] | "writeline", [file, line] | "tee", [file, line] =>
    let key ← fileKey context file
    let target ← localTarget context line
    let old ← localValue context target site
    let text ← if name == "readline" then pure "" else lineText old site
    let result ← transfer site (FileStore.transferLine name key text limit site)
    replaceLine context target old result site
  | "write", l :: v :: opts | "owrite", l :: v :: opts | "hwrite", l :: v :: opts =>
    let target ← localTarget context l
    let old ← localValue context target site
    let text ← lineText old site
    let data ← eval context v
    let options ← opts.mapM (eval context)
    let result ← TextFields.render name v.type data options (limit - text.length) site
    replaceLine context target old (text ++ result) site
  | "read", l :: v :: xs | "oread", l :: v :: xs | "hread", l :: v :: xs | "sread", l :: v :: xs =>
    consumeField context name l v xs.head? site
  | _, _ => errorAt site .unsupported s!"unsupported STD.TEXTIO procedure {name}"

/-- Run a nonsuspending procedure. Capture destinations before entry,
then apply conversions and copy values back to the original caller. -/
private partial def executeProcedure (context : EvaluationContext) (id : DeclId)
    (args : List Expr) (origin : Origin) (receiver : Option DeclId) : EvalM EvaluationContext := do
  let library := valueLibrary context
  if library.names.declarations[id.index]!.predefined then
    if let some op := library.index.implicitOperators.find? (·.declaration == id) then
      if op.layout == .deallocate then return ← disposeVariable context args origin
      if op.layout == .fileProcedure then return ← fileProcedure context op.operator args origin
  if let some name := textIOName? library id then
    return ← textProcedure context name args origin
  let (body, signature) ← implementation context id origin
  let (values, writes) ← procedureArguments context signature args origin
  let active ← methodFrame context receiver origin
  let frame ← callFrame context active body signature args values
  let (flow, final) ← execute frame body.statements
  unless flow matches .normal | .procedureReturn do fail origin "invalid control flow leaving a procedure"
  let inherited := (captured context body).locals
  let locals := context.locals.map fun (key, old) =>
    (key, if inherited.lookup key |>.isSome then (final.locals.lookup key).getD old else old)
  let mut caller := {context with locals}
  for (target, paths, output) in writes do
    caller ← storeLocal caller target paths (← eval final output)
  return caller

private partial def bounds (context : EvaluationContext) (range : DiscreteRange) : EvalM Bounds := do
  let mut direction := range.direction
  if let some ascending := range.ascending then
    if (← eval context ascending) == boolValue false then
      direction := if direction == .to then .downto else .to
  if let some key := range.directionOf then
    let some actual := (context.arrays.lookup key).bind (·.indices[range.dimension]?)
      | fail range.left.origin "formal RANGE lacks actual bounds"
    if actual.direction == .downto then
      direction := if direction == .to then .downto else .to
  return {left := ← eval context range.left, right := ← eval context range.right, direction}

/-- Resolve nested arithmetic calls once, carrying their value and shape together. -/
private partial def arithmeticCall (context : EvaluationContext) (e : Expr) (id : DeclId)
    (args : List Expr) : EvalM (Option Fixed.Output) := do
  let library := context.design.program.behavior.library
  let some (pkg, settings) := arithmeticSettings library id | return none
  let .callable signature ← Behavior.binding library id | return none
  let some op := signature.primitive.filter (· != "&") | return none
  let generics ← settings.mapM (eval context)
  let inputs ← args.mapM fun arg => do
    if needsBounds library arg.type then
      if let .call (.declaration nested) children := arg.term then
        if let some out ← arithmeticCall context arg nested children then
          return ← liftM (arithmeticInput library arg.type out.value (arithmeticIndices arg.type out) arg.origin)
    let value ← eval context arg
    let indices ← if needsBounds library arg.type then do
        pure (← expressionSubtype context arg).indices
      else pure []
    liftM (arithmeticInput library arg.type value indices arg.origin)
  match pkg.evaluate library op e.type inputs generics with
  | .error message => fail e.origin s!"{pkg.name.toUpper}.{op}: {message}"
  | .ok out =>
    for (kind, message) in out.prior do
      if kind != .warning then fail e.origin message
    if out.kind != .warning then fail e.origin (out.message.getD "numeric conversion failed")
    return some out

/-- A concatenation may join arrays, individual elements, or both. Its
first contributing operand determines any open element constraints. If
both arrays are null the right operand supplies the result (§9.2.5). -/
private partial def concatenationSubtype (context : EvaluationContext) (expression : Expr)
    (subtype : SubtypeInstance) (args : List Expr) : EvalM SubtypeInstance := do
  let library := context.design.program.behavior.library
  let .array [index] _ := library.types[expression.type.index]!.shape
    | fail expression.origin "invalid concatenation result"
  let some range := (← concrete context index none).scalarRange
    | fail expression.origin "missing concatenation index range"
  let [left, right] := args | fail expression.origin "missing concatenation operand"
  let a ← eval context left
  let b ← eval context right
  let some (.array xs) := concatenate expression.type args [a, b]
    | fail expression.origin "invalid concatenation operands"
  let arg := if left.type == expression.type && a == .array [] then right else left
  let some child := subtype.components.head? | fail expression.origin "missing array element"
  let source ← if xs.isEmpty || child.needsBounds library then
      expressionSubtype context arg else pure subtype
  let bounds ← concatenationBounds range xs.length source.indices expression.origin
  let element := if arg.type == expression.type then source.components.headD child else source
  return {subtype with indices := [bounds], components := [child.fromActual element]}

/-- Recover an open function result's bounds from the operands of an
implicit operation or from the return expression of a user function. -/
private partial def callSubtype (context : EvaluationContext) (expression : Expr)
    (subtype : SubtypeInstance) (id : DeclId) (args : List Expr) : EvalM (Option SubtypeInstance) := do
  let library := valueLibrary context
  let .callable signature ← Behavior.binding library id | fail expression.origin "invalid call"
  if signature.primitive == some "&" then
    return some (← concatenationSubtype context expression subtype args)
  if let some op := signature.primitive.filter fun op =>
      isExtremum op && library.names.declarations[id.index]!.predefined then
    if let [a, b] := args then
      let some left := extremumLeft? op (← eval context a) (← eval context b)
        | fail expression.origin "invalid extremum operands"
      return some (subtype.fromActual (← expressionSubtype context (if left then a else b)))
  if let some pos := signature.primitive.bind (logicalRangeSource library id · expression.type args) then
    return some (subtype.fromActual (← expressionSubtype context args[pos]!))
  if signature.primitive.any isPredefinedShift && library.names.declarations[id.index]!.predefined then
    if let arg :: _ := args then
      return some {subtype with indices := (← expressionSubtype context arg).indices}
  if let some out ← arithmeticCall context expression id args then
    return some {subtype with indices := arithmeticIndices expression.type out}
  if signature.primitive.isNone then
    let (result, frame) ← functionResult context id args (← args.mapM (eval context)) expression.origin expression.receiver
    return some (subtype.fromActual (← expressionSubtype frame result))
  return none

/-- A resolver receives an anonymous vector in the index subtype's direction.
The vector may be empty when all sources disconnect. -/
private partial def resolverSubtype (context : EvaluationContext) (expression : Expr)
    (subtype : SubtypeInstance) (index : SubtypeId) (count : Nat) : EvalM SubtypeInstance := do
  let some range := (← concrete context index none).scalarRange
    | fail expression.origin "resolver index subtype has no bounds"
  let some left := rank? range.left | fail expression.origin "invalid resolver index"
  let distance := Int.ofNat count - 1
  let last := if range.direction == .to then left + distance else left - distance
  if count > range.length.getD 0 then fail expression.origin "too many sources for resolver"
  let right := match range.left with
    | .enumeration _ => Value.enumeration last.toNat
    | _ => Value.number (Rat.ofInt last)
  return {subtype with indices := [{range with right}]}

/-- A shape query can execute a function body to reach its return. Retain
the fuel cost but never commit effects of that speculative execution. -/
private partial def previewSubtype (context : EvaluationContext) (e : Expr) : EvalM SubtypeInstance := do
  let saved ← get
  let (result, state) ← liftM ((expressionSubtype context e).run
    {saved with cutoff := none, notices := none})
  set {saved with fuel := state.fuel}
  return result

/-- Aggregate field expressions are already in declaration order. An array
has a single element subtype, including when its elements are records. -/
private partial def aggregateSubtype (ctx : EvaluationContext) (e : Expr)
    (target : SubtypeInstance) (items : List AggregateItem) : EvalM SubtypeInstance := do
  let library := valueLibrary ctx
  match library.types[e.type.index]!.shape with
  | .record _ =>
    let mut fields := #[]
    for field in target.components, item in items do
      if field.needsBounds library then
        fields := fields.push (field.fromActual (← expressionSubtype ctx item.value))
      else fields := fields.push field
    return {target with components := fields.toList}
  | .array (index :: rest) _ =>
    let mut result := target
    if rest.isEmpty && target.indices.isEmpty then
      let .array values ← eval ctx e | fail e.origin "expected a vector"
      result ← resolverSubtype ctx e target index values.length
    if let some child := target.components.head? then
      if child.needsBounds library then
        if let some item := items.head? then
          let source ← expressionSubtype ctx item.value
          -- A matrix row and a sequence association each contribute
          -- their element subtype, not another array dimension.
          let element := if !rest.isEmpty || item.value.type == e.type then
              source.components.headD child else source
          result := {result with components := [child.fromActual element]}
    return result
  | _ => return target

/-- A selection of a concrete composite inherits the bounds at the selected
position, even if its type declaration leaves those bounds open. -/
private partial def componentSubtype (ctx : EvaluationContext) (e : Expr)
    (target : SubtypeInstance) : EvalM SubtypeInstance := do
  match e.term with
  | .index parent _ =>
    let source ← expressionSubtype ctx parent
    return target.fromActual (source.components.headD target)
  | .field parent id =>
    let .field pos ← SelectionStep.recordField (valueLibrary ctx) parent.type id e.origin
      | fail e.origin "expected a field"
    let source ← expressionSubtype ctx parent
    return target.fromActual (source.components[pos]?.getD target)
  | .slice parent _ | .convert _ parent | .qualify _ parent | .arrayView _ parent =>
    return target.fromActual (← expressionSubtype ctx parent)
  | .aggregate items => aggregateSubtype ctx e target items
  | _ => return target

/-- Specialize an expression's result, preserving the bounds of actual
parameters, designated variables, slices and unconstrained returns. -/
private partial def expressionSubtype (context : EvaluationContext) (expression : Expr) : EvalM SubtypeInstance := do
  if let .dereference access := expression.term then
    return (← dereference context access expression.origin).2.subtype
  if let .checkSubtype _ value := expression.term then return ← expressionSubtype context value
  if let .reference id := expression.term then
    if let some actual := context.arrays.lookup id then return actual
    if let some field ← member? context id then return field.subtype
    if let some oid := findObject context.design context.owner id then return context.design.objects[oid.index]!.subtype
  let library := context.design.program.behavior.library
  let sid := expression.subtype.getD (library.types[expression.type.index]!).firstSubtype
  let template ← concrete context sid none
  unless template.needsBounds library do return template
  let subtype ← componentSubtype context expression template
  unless subtype.needsBounds library do return subtype
  if producesText library expression then
    let .array xs ← eval context expression | fail expression.origin "expected a STRING result"
    return {subtype with indices := [textBounds xs.length]}
  if let .call (.declaration id) args := expression.term then
    if let some result ← callSubtype context expression subtype id args then return result
  if subtype.indices.isEmpty && Builtin.numericVector expression.type then
    -- Infer bounds for objects declared with an open numeric subtype.
    -- The strength conversions delegate to STD_LOGIC_1164's 1-based arrays.
    if let .call (.declaration id) _ := expression.term then
      if let .callable signature ← Behavior.binding library id then
        if let some op := signature.primitive then
          if op != "&" then
            let .array xs ← eval context expression | fail expression.origin "expected a numeric vector"
            return {subtype with indices := [numericBounds op xs.length]}
  if subtype.indices.isEmpty then
    if let .literal (.array values) := expression.term then
      if let .array [index] _ := library.types[expression.type.index]!.shape then
        return ← resolverSubtype context expression subtype index values.length
  return subtype

private partial def concrete (context : EvaluationContext) (sid : SubtypeId) (inferred : Option SubtypeInstance)
    (deferIndices := false) : EvalM SubtypeInstance := do
  tick {}
  let library := context.design.program.behavior.library
  let source ← Behavior.subtype library sid
  if !deferIndices && source.declaration.isSome then
    if let some saved := cachedBounds context sid then
      return inferred.map saved.fromActual |>.getD saved
    if let some prior := source.inherited then
      if let some saved := cachedBounds context prior then
        let resolved := inferred.map saved.fromActual |>.getD saved
        return {resolved with template := sid}
  let mut result : SubtypeInstance := {template := sid, type := typeIdentity context.design context.owner source.base, resolved := source.resolution.isSome}
  match source.constraint with
  | .scalar range => result := {result with scalarRange := some (← bounds context range)}
  | .array ranges =>
    let mut indices := []
    for (range,position) in (if deferIndices then [] else ranges).zipIdx do
      if let some range := range then indices := indices ++ [← bounds context range]
      else if let some inferred := inferred then
        let some bound := inferred.indices[position]? | fail {} "unconstrained array port has no actual bounds"
        indices := indices ++ [bound]
    result := {result with indices}
  | _ => pure ()
  match source.shape library.types[source.base.index]!.shape with
  | .enumeration literals =>
    if result.scalarRange.isNone then result := {result with scalarRange := some {left := .enumeration 0, right := .enumeration (literals.length-1), direction := .to}}
  | .array indices element =>
    let child ← concrete context element (inferred.bind (·.components.head?))
    result := {result with components := [child]}
    if result.indices.length != indices.length then
      if let some inferred := inferred then result := {result with indices := inferred.indices}
  | .record fields =>
    let mut children := []
    for ((_,sid),position) in fields.zipIdx do children := children ++ [← concrete context sid (inferred.bind (fun s => s.components[position]?))]
    result := {result with components := children}
  | _ => pure ()
  return result

private partial def defaultValue (context : EvaluationContext) (subtype : SubtypeInstance) : EvalM (Option Value) := do
  tick {}
  let shape := (context.design.program.behavior.library.types[subtype.type.template.index]!).shape
  match shape with
  | .enumeration _ => return some (subtype.scalarRange.map (·.left) |>.getD (.enumeration 0))
  | .integer | .real | .physical _ => return subtype.scalarRange.map (·.left)
  | .access _ => return some .null_
  | .array dimensions _ =>
    if subtype.indices.length != dimensions.length then return none
    let mut size := 1
    for bounds in subtype.indices do
      let some length := bounds.length | fail {} "array has invalid bounds"
      size := size*length
      if size > context.design.limits.maxLeaves then fail {} "array exceeds elaboration resource bound"
    if size == 0 then return some (.array [])
    let some child := subtype.components.head? | fail {} "array has no element subtype"
    let some value ← defaultValue context child | return none
    return some (.array (List.replicate size value))
  | .record _ =>
    let mut values := []
    for child in subtype.components do
      let some value ← defaultValue context child | return none
      values := values ++ [value]
    return some (.record values)
  | _ => return none

private partial def choiceMatches (context : EvaluationContext) (index : Int) (choice : Choice) : EvalM Bool := do
  match choice with
  | .others => return true
  | .value expression => return (rank? (← eval context expression)) == some index
  | .range range =>
    let range ← bounds context range
    let some a := rank? range.left | return false
    let some b := rank? range.right | return false
    return if range.direction == .to then a ≤ index && index ≤ b else b ≤ index && index ≤ a
  | _ => return false

private partial def execute (context : EvaluationContext) (statements : List Behavior.Statement) : EvalM (Flow × EvaluationContext) := do
  let mut context := context
  for statement in statements do
    tick statement.origin
    let (flow,next) ← executeOne context statement
    context := next
    match flow with
    | .normal => pure ()
    | _ => return (flow,context)
  return (.normal,context)

private partial def executeOne (context : EvaluationContext) (statement : Behavior.Statement) : EvalM (Flow × EvaluationContext) := do
  match statement.node with
  | .null_ => return (.normal,context)
  | .return_ (some expression) => return (.return_ expression,context)
  | .return_ none => return (.procedureReturn, context)
  | .call id args => return (.normal, ← executeProcedure context id args statement.origin statement.receiver)
  | .assignVariable target value =>
    let targets ← (Behavior.destinations target).mapM (localTarget context)
    return (.normal, ← storeLocal context target targets (← eval context value))
  | .branch condition yes no => execute context (if ← boolean (← eval context condition) condition.origin then yes else no)
  | .case_ matching selector alternatives =>
    let value ← eval context selector
    if matching then
      let plan ← liftM <| Behavior.Matching.compile (valueLibrary context) selector alternatives
      liftM <| plan.check value selector.origin
      for arm in plan.arms, alt in alternatives do
        if Behavior.Matching.accepts arm value then return ← execute context alt.statements
      fail selector.origin "no matching alternative"
    let mut otherwise := none
    for alternative in alternatives do
      for choice in alternative.choices do
        if choice == .others then otherwise := some alternative.statements
        else
          let selected ← match choice with
            | .value expression => pure ((← eval context expression) == value)
            | _ => if let some index := rank? value then choiceMatches context index choice else pure false
          if selected then return ← execute context alternative.statements
    if let some statements := otherwise then execute context statements else fail statement.origin "case has no matching alternative"
  | .next_ scope condition | .exit_ scope condition =>
    let selected ← condition.mapM (fun expression => do boolean (← eval context expression) expression.origin)
    return (if selected.getD true then (match statement.node with | .next_ .. => .next_ scope | _ => .exit_ scope) else .normal,context)
  | .loop_ scope scheme statements =>
    let range ← match scheme with | .for_ id range => pure (some (id,← bounds context range)) | _ => pure none
    iterate context scope scheme statements range 0
  | .assert_ condition message severity =>
    unless ← boolean (← eval context condition) condition.origin do
      emitNotice context statement.origin true message severity
    return (.normal,context)
  | .report message severity =>
    emitNotice context statement.origin false (some message) severity
    return (.normal,context)
  | _ => fail statement.origin "statement is not executable in an elaboration-time pure function"

/-- Evaluate message expressions only for a report or a failed assertion.
Ordinary elaboration still rejects an assertion failure at its source. -/
private partial def emitNotice (context : EvaluationContext) (origin : Origin)
    (assertion : Bool) (message severity : Option Expr) : EvalM Unit := do
  if (← get).notices.isNone then
    if assertion then fail origin "assertion failed during elaboration function evaluation"
    return
  let text ← message.mapM (eval context)
  let severity ← severity.mapM (eval context)
  recordNotice context.design {assertion, text, severity, origin}

private partial def iterate (context : EvaluationContext) (scope : ScopeId) (scheme : Behavior.LoopScheme)
    (statements : List Behavior.Statement) (range : Option (DeclId × Bounds)) (offset : Nat) : EvalM (Flow × EvaluationContext) := do
  tick {}
  let mut context := context
  if let some (id,bounds) := range then
    let some length := bounds.length | fail {} "loop has invalid discrete bounds"
    if offset ≥ length then return (.normal,context)
    let some first := rank? bounds.left | fail {} "loop has invalid bounds"
    let position := if bounds.direction == .to then first+(offset : Int) else first-(offset : Int)
    let value := match bounds.left with | .enumeration _ => Value.enumeration position.toNat | _ => .number (Rat.ofInt position)
    context := {context with locals := (id,value) :: context.locals.filter (fun (key,_) => key != id)}
  if let .while_ condition := scheme then
    if !(← boolean (← eval context condition) condition.origin) then return (.normal,context)
  let (flow,nextContext) ← execute context statements
  context := nextContext
  match flow with
  | .normal => iterate context scope scheme statements range (offset+1)
  | .next_ target => if target == scope then iterate context scope scheme statements range (offset+1) else pure (flow,context)
  | .exit_ target => return (if target == scope then .normal else flow,context)
  | _ => return (flow,context)
end

/-- A preview starts from the committed state. Its writes are discarded
unless the caller commits this evaluation as a declaration initializer. -/
private def preview (design : Design) : EvaluationState :=
  {fuel := design.limits.evaluationFuel, heap := design.initialHeap,
   members := design.initialMembers, files := design.initialFiles, privateFiles := design.privateFiles}

/-- Publish reports and changes to shared objects together. A failed
initializer cannot expose partially initialized fields to another call. -/
private def commitEffects (design : Design) (path : String) (cutoff : Option Nat)
    (action : EvalM α) : Initializing (α × Design) := do
  let (value, state) ← action.run {preview design with
    notices := some #[], cutoff := cutoff.map (path, ·)}
  let emitted := (state.notices.getD #[]).map (path, ·)
  let shared := if state.temporary == 0 then state.members else
    state.members.filter fun receiver _ => receiver.root < design.objects.size
  let files := state.files.map fun store =>
    {store with handles := state.localFiles.foldl (fun map key => map.erase key) store.handles}
  return (value, {design with
    initialFiles := files
    privateFiles := state.privateFiles
    initialNotices := design.initialNotices ++ emitted
    initialMembers := shared
    initialHeap := state.heap})

/-- Open a design file in declaration order when records were supplied
at elaboration. The same file object stays open into simulation. -/
def initializeFileUntil (design : Design) (owner : InstanceId) (path : String)
    (object : ObjectId) (opening : Option FileOpening) (cutoff : Option Nat) : Initializing Design := do
  if design.initialFiles.isNone then return design
  let action := openDeclaration {design, owner} (objectHandle object.index) opening
  return (← commitEffects design path cutoff action).2

/-- A shared receiver becomes available to later declarations as one unit.
A deferred tree keeps none of the tentative writes or messages. -/
def initializeReceiverUntil (design : Design) (owner : InstanceId) (path : String)
    (object : ObjectId) (scope : ScopeId) (cutoff : Option Nat) : Initializing Design := do
  let prepare := prepareMembers {design, owner} design.limits.maxDepth {root := object.index} scope
  let (ready, updated) ← commitEffects design path cutoff prepare
  return if ready then updated else design

/-- Evaluate a declaration once and retain the resulting shared state. -/
def evaluateInitializerUntil (design : Design) (owner : InstanceId) (path : String)
    (expression : Expr) (cutoff : Option Nat) : Initializing (Value × Design) :=
  commitEffects design path cutoff (eval {design, owner} expression)

/-- Open a file while preparing a reusable design without a severity cutoff. -/
def initializeFile (design : Design) (owner : InstanceId) (path : String)
    (object : ObjectId) (opening : Option FileOpening) : Result Design :=
  Initializing.complete (initializeFileUntil design owner path object opening none)

/-- Prepare a shared receiver for replay with any stopping policy. -/
def initializeReceiver (design : Design) (owner : InstanceId) (path : String)
    (object : ObjectId) (scope : ScopeId) : Result Design :=
  Initializing.complete (initializeReceiverUntil design owner path object scope none)

/-- Retain all initializer effects when preparing a reusable design. -/
def evaluateInitializer (design : Design) (owner : InstanceId) (path : String)
    (expression : Expr) : Result (Value × Design) :=
  Initializing.complete (evaluateInitializerUntil design owner path expression none)

/-- Execute bounds in declaration order. The other specialization queries
are previews and must not repeat observable effects. -/
def initializeSubtype (design : Design) (owner : InstanceId) (path : String)
    (sid : SubtypeId) (inferred : Option SubtypeInstance) (cutoff : Option Nat) :
    Initializing (SubtypeInstance × Design) :=
  commitEffects design path cutoff (concrete {design,owner} sid inferred)

/-- Value and shape queries run on a private copy without a stopping policy. -/
private def inspectValue (action : EvalM α) (state : EvaluationState) : Result (α × EvaluationState) :=
  Initializing.complete (action.run state)

/-- Evaluate an expression without committing writes or reports. -/
def evaluate (design : Design) (owner : InstanceId) (expression : Expr) : Result Value := do
  return (← inspectValue (eval {design,owner} expression) (preview design)).1

/-- Evaluate an initializer or resolver, preserving messages in statement order. -/
def evaluateWithNotices (design : Design) (owner : InstanceId) (expression : Expr) :
    Result (Value × Array EvaluationNotice) := do
  let (value, state) ← inspectValue (eval {design, owner} expression) {
    preview design with notices := some #[]}
  return (value, state.notices.getD #[])

def specialize (design : Design) (owner : InstanceId) (subtype : SubtypeId) (inferred : Option SubtypeInstance := none) : Result SubtypeInstance := do
  return (← inspectValue (concrete {design,owner} subtype inferred) (preview design)).1

/-- Specialize an array's element subtype while leaving frame-dependent
index expressions to the sequential evaluator. -/
def arrayTemplate (design : Design) (owner : InstanceId) (sid : SubtypeId) : Result SubtypeInstance := do
  return (← inspectValue (concrete {design,owner} sid none true) (preview design)).1

def inferExpressionSubtype (design : Design) (owner : InstanceId) (expression : Expr) : Result SubtypeInstance := do
  return (← inspectValue (expressionSubtype {design,owner} expression) (preview design)).1

def initialDefault (design : Design) (owner : InstanceId) (subtype : SubtypeInstance) : Result (Option Value) := do
  return (← inspectValue (defaultValue {design,owner} subtype) (preview design)).1

def evaluateBounds (design : Design) (owner : InstanceId) (range : DiscreteRange) : Result Bounds := do
  return (← inspectValue (bounds {design,owner} range) (preview design)).1

end LeanVHDL.ResolvedCore.Semantic.Concurrent

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

/-- Configuration paths select source blocks and enclosing component instances;
selected generate values are evaluated in the enclosing elaborated context. -/
def configurationAncestorsMatch (design : Design) (owner : InstanceId)
    (ancestors : List (ScopeId × DeclId × InstantiationSelection)) : Bool :=
  ancestors.all fun (scope,component,selection) => Id.run do
    let mut current := some owner
    for _ in [:design.instances.size+1] do
      let some id := current | break
      let node := design.instances[id.index]!
      if let some reference := node.source then
        if reference.scope == scope then
          if let some region := design.program.regions.find? (·.scope == scope) then
            if let some statement := region.statements[reference.position]? then
              if let .instance target := statement.node then
                let selected := match selection with | .all | .others => true | .labels labels => statement.label.any labels.contains
                if target.target == .component component && selected then return true
      current := node.parent
    return false

def configurationChoiceMatches (design : Design) (owner : InstanceId) (value : Value) (choice : Choice) : Result Bool := do
  match choice with
  | .value expression => return (← evaluate design owner expression) == value
  | .range range =>
    let bounds ← evaluateBounds design owner range
    let some a := rank? bounds.left | return false
    let some b := rank? bounds.right | return false
    let some n := rank? value | return false
    return if bounds.direction == .to then a ≤ n && n ≤ b else b ≤ n && n ≤ a
  | _ => return false

def configurationBlocksMatch (design : Design) (owner : InstanceId) (blocks : List BlockSelection) : Result Bool := do
  for selection in blocks do
    let mut current := some owner
    let mut found := false
    for _ in [:design.instances.size+1] do
      let some id := current | break
      let node := design.instances[id.index]!
      if node.scopes.contains selection.scope then
        if let some choice := selection.choice then
          if let some value := node.generateValue then
            found ← configurationChoiceMatches design (node.lexicalParent.getD id) value choice
        else found := true
        break
      current := node.parent
    if !found then return false
  return true

end LeanVHDL.ResolvedCore.Semantic.Concurrent
