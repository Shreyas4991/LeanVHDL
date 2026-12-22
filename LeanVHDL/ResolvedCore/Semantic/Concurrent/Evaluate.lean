/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Model

/-!
# Evaluation during hierarchy elaboration

The elaborator evaluates expressions in the context of a particular instance. This
determines generic values, object defaults, subtype bounds and the choices that select
generate branches or configuration rules.

The evaluator follows lexical scopes to find objects and supports bounded execution of a
subset of pure functions.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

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
  let mut current := some owner
  for _ in [:design.instances.size+1] do
    let some id := current | break
    let some inst := design.instances[id.index]? | return none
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
  locals : List (DeclId × Value) := []
  /-- Bounds of array parameters captured in the current call frame. -/
  arrays : List (DeclId × SubtypeInstance) := []
  deriving Inhabited

private abbrev EvalM := StateT Nat (Except Diagnostics)
private def tick (origin : Origin) : EvalM Unit := do
  let fuel ← get
  if fuel == 0 then liftM (errorAt origin .unsupported "elaboration evaluation exhausted its explicit resource bound")
  set (fuel-1)
private def fail (origin : Origin) (message : String) : EvalM α := liftM (errorAt origin .unsupported message)

/-- A transient evaluation environment. The typed source library is immutable;
only values already elaborated in this lexical inst are substituted. -/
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

/-- Map each left-to-right position to the association that supplies it.
Choose before reading values so a null range never evaluates the expression
it covers. Both elaboration and execution use this order. -/
def aggregateOrder (library : Library) (type : TypeId) (items : List AggregateItem) (indices : List Bounds)
    (limit : Nat) (origin : Origin) : Result (Array Nat) := do
  let some lengths := indices.mapM Bounds.length | errorAt origin .invalidCore "invalid aggregate bounds"
  let some count := lengths.head? | errorAt origin .unsupported "array aggregate has no bounds"
  if count > limit || lengths.foldl (· * ·) 1 > limit then
    errorAt origin .unsupported "aggregate exceeds the element limit"
  -- A lone named association defines the entire range, including
  -- when its endpoints depend on a parameter in this call.
  if let [item] := items then
    if item.choices.length == 1 && item.value.type != type then return Array.replicate count 0
  let bounds := indices.head!
  let some left := rank? bounds.left | errorAt origin .invalidCore "non-discrete aggregate index"
  let mut order := Array.replicate count items.length
  let mut fallback := none
  let mut pos := 0
  for item in items, i in [:items.length] do
    if item.choices.isEmpty then
      let width ← if item.value.type != type then pure 1 else do
        let some part := attributeSubtype library (.value item.value)
          | errorAt origin .invalidCore "missing array association subtype"
        let .array [some range] := part.constraint
          | errorAt origin .unsupported "array association requires a constraint"
        let some length := rangeLength library range
          | errorAt origin .unsupported "array association requires static bounds"
        pure length
      if pos + width > count then errorAt origin .typeMismatch "too many positional elements"
      for j in [pos:pos+width] do order := order.set! j i
      pos := pos + width
    for choice in item.choices do
      if choice == .others then
        fallback := some i
        continue
      let (start, direction, size) ← match choice with
        | .value v => pure (v, Direction.to, 1)
        | .range r => do
          let some n := rangeLength library r | errorAt origin .unsupported "nonstatic choice range"
          pure (r.left, r.direction, n)
        | _ => errorAt origin .invalidCore "invalid array choice"
      let some first := staticValue library start >>= rank?
        | errorAt origin .unsupported "nonstatic aggregate choice"
      for j in [:size] do
        let n := if direction == .to then first + j else first - j
        let offset := if bounds.direction == .to then n - left else left - n
        if offset < 0 || offset.toNat ≥ count then errorAt origin .typeMismatch "choice outside aggregate"
        if order[offset.toNat]! != items.length then errorAt origin .typeMismatch "overlapping choices"
        order := order.set! offset.toNat i
  for i in [:count] do
    if order[i]! == items.length then
      let some fill := fallback | errorAt origin .typeMismatch "uncovered aggregate position"
      order := order.set! i fill
  -- A slice association is evaluated once for its entire range. Repeated
  -- scalar associations still require a separate evaluation per element.
  let entries := items.toArray
  let mut plan := #[]
  for i in order do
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

/-- A matrix shape is a list of lengths. Positional assignment and
conversion require equality on every axis. Only equality comparison
also treats two null matrices as comparable across different shapes. -/
def matchingDimensions (left right : List Bounds) (compareNull := false) : Bool :=
  let a := left.map (·.length)
  let b := right.map (·.length)
  a == b || (compareNull && a.contains (some 0) && b.contains (some 0))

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
  | normal | return_ (expression : Expr) | next_ (loop : ScopeId) | exit_ (loop : ScopeId)
  deriving Inhabited

mutual
private partial def eval (context : EvaluationContext) (expression : Expr) : EvalM Value := do
  tick expression.origin
  let result ← evalRaw context expression
  match Binary64.typed context.design.program.behavior.library expression.type result with
  | .ok value => return value
  | .error message => errorAt expression.origin .invalidLiteral message

/-- Child expressions pass through eval so each scalar operation rounds
before the next one consumes its result. -/
private partial def evalRaw (context : EvaluationContext) (expression : Expr) : EvalM Value := do
  let library := valueLibrary context
  -- A flat literal no longer carries enough information to check shape.
  -- Validate before constant folding can discard the source dimensions.
  if let .array (_ :: _ :: _) _ := library.types[expression.type.index]!.shape then
    match expression.term with
    | .arrayView _ inner | .checkSubtype _ inner | .convert _ inner | .qualify _ inner =>
      let destination ← concrete context (expression.subtype.getD
        library.types[expression.type.index]!.firstSubtype) none
      if !destination.indices.isEmpty then
        let actual ← expressionSubtype context inner
        if actual.indices.isEmpty then fail inner.origin "missing source array dimensions"
        unless matchingDimensions destination.indices actual.indices do
          errorAt expression.origin .typeMismatch "array dimensions do not match target lengths"
    | _ => pure ()
  if let some value := staticValue library expression then return value
  match expression.term with
  | .literal v => return v
  | .reference id =>
    if let some (_,value) := context.locals.find? (fun (key,_) => key == id) then return value
    if let some oid := findObject context.design context.owner id then
      if let some value := context.design.objects[oid.index]!.initial then return value
    if let some (.object object) := library.bindings[id.index]?.join then
      if object.class_ == .constant then
        if let some value := object.initial then return ← eval context value
    fail expression.origin "object has no elaboration-time value"
  | .call callee args =>
    if let .declaration id := callee then
      if let some result ← arithmeticCall context expression id args then return result.value
    let values ← args.mapM (eval context)
    match callee with
    | .primitive op =>
      let some result := evalOperation library op (args.head?.map (·.type) |>.getD expression.type) expression.type values
        | fail expression.origin "predefined operation has no elaboration-time value"
      return result
    | .declaration id =>
      let .callable callable ← Behavior.binding library id | fail expression.origin "callee is not a function"
      if let some op := callable.primitive then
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
        let some result := evalOperation library op domain expression.type values
          | fail expression.origin "history-dependent or invalid operation in elaboration expression"
        return result
      -- Elaboration precedes the first simulation cycle. Only STANDARD.NOW
      -- has this special value. Ordinary calls read the current snapshot.
      if isNow library id then return .number 0
      if !callable.pure_ then fail expression.origin "impure elaboration function evaluation is not implemented"
      let (result, frame) ← functionResult context id args values expression.origin
      eval frame result
  | .arrayView _ value | .checkSubtype _ value | .qualify _ value => eval context value
  | .convert target value => return convertValue library target (← eval context value)
  | .aggregate items =>
    match (library.types[expression.type.index]!).shape with
    | .record _ => return .record (← items.mapM (fun item => eval context item.value))
    | .array dimensions _ =>
      let subtype ← expressionSubtype context expression
      let order ← aggregateOrder library expression.type items subtype.indices context.design.limits.maxLeaves expression.origin
      let entries := items.toArray
      let values ← order.toList.mapM fun i => eval context entries[i]!.value
      liftM <| assembleArray expression.type dimensions.length entries order values expression.origin
    | _ => fail expression.origin "unsupported elaboration aggregate"
  | .field record field =>
    let .record values ← eval context record | fail expression.origin "field selection on non-record"
    let .record fields := (library.types[record.type.index]!).shape | fail expression.origin "invalid record type"
    let some (_,position) := fields.zipIdx.find? (fun ((id,_),_) => id == field) | fail expression.origin "record field is absent"
    let some value := values[position]? | fail expression.origin "record value is incomplete"
    return value
  | .slice array range =>
    let .array values ← eval context array | fail expression.origin "slicing a non-array value"
    let [source] := (← expressionSubtype context array).indices
      | fail expression.origin "missing slice source bounds"
    let view ← bounds context range
    unless view.direction == source.direction do
      fail expression.origin "slice direction differs from the array direction"
    let some count := view.length | fail expression.origin "invalid slice bounds"
    if count == 0 then return .array []
    let some first := rank? source.left | fail expression.origin "invalid array bound"
    let some start := rank? view.left | fail expression.origin "invalid slice bound"
    let offset := if view.direction == .to then start - first else first - start
    if offset < 0 || offset.toNat + count > values.length then
      fail expression.origin "slice exceeds array bounds"
    return .array ((values.drop offset.toNat).take count)
  | .index array indices =>
    let .array values ← eval context array | fail expression.origin "indexing a non-array value"
    let subtype ← expressionSubtype context array
    unless subtype.indices.length == indices.length do fail expression.origin "missing array bounds"
    let mut position := 0
    for range in subtype.indices, index in indices do
      let some left := rank? range.left | fail expression.origin "invalid index bounds"
      let some length := range.length | fail expression.origin "invalid index length"
      let some n := rank? (← eval context index) | fail expression.origin "invalid index value"
      let offset := if range.direction == .to then n-left else left-n
      if offset < 0 || offset.toNat ≥ length then fail expression.origin "array index is out of range"
      position := position * length + offset.toNat
    let some value := values[position]? | fail expression.origin "array index is out of range"
    return value
  | .attribute_ base name args =>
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
  | _ => fail expression.origin "expression has no supported elaboration-time evaluation"

/-- Keep the frame at the return statement until the caller has resolved
the result. This lets a pure function return an unconstrained array whose
bounds depend on the actuals, even in a constant initializer. -/
private partial def functionResult (context : EvaluationContext) (id : DeclId)
    (args : List Expr) (values : List Value) (origin : Origin) : EvalM (Expr × EvaluationContext) := do
  tick origin
  let library := context.design.program.behavior.library
  let some body := context.design.program.behavior.bodyFor? id
    | fail origin "function body is unavailable during elaboration"
  let .subprogram bodyId := body.owner | fail origin "invalid function body owner"
  let .callable signature ← Behavior.binding library bodyId | fail origin "function body has no profile"
  if context.depth ≥ context.design.limits.maxFunctionDepth then
    liftM (errorAt origin .executionLimit "elaboration function call depth exceeded")
  let mut calleeContext := {context with depth := context.depth + 1, locals := [], arrays := []}
  for formal in signature.parameters, value in values, actual in args do
    if let some key := formal.declaration then
      calleeContext := {calleeContext with locals := (key, value) :: calleeContext.locals}
      if let .array _ := value then
        let inferred ← expressionSubtype context actual
        let subtype ← concrete context formal.subtype (some inferred)
        calleeContext := {calleeContext with arrays := (key, subtype) :: calleeContext.arrays}
  for id in (library.names.scopes[body.scope.index]!).declarations do
    if let some (.object object) := library.bindings[id.index]?.join then
      if object.class_ != .parameter then
        if let some initial := object.initial then calleeContext := {calleeContext with locals := calleeContext.locals ++ [(id,← eval calleeContext initial)]}
        else
          let sid ← concrete calleeContext object.subtype none
          if let some value ← defaultValue calleeContext sid then calleeContext := {calleeContext with locals := calleeContext.locals ++ [(id,value)]}
  let (flow, frame) ← execute calleeContext body.statements
  let .return_ result := flow | fail origin "elaboration function completed without a return value"
  return (result, frame)

private partial def bounds (context : EvaluationContext) (range : DiscreteRange) : EvalM Bounds := do
  let mut direction := range.direction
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

private partial def expressionSubtype (context : EvaluationContext) (expression : Expr) : EvalM SubtypeInstance := do
  if let .checkSubtype _ value := expression.term then return ← expressionSubtype context value
  if let .reference id := expression.term then
    if let some actual := context.arrays.lookup id then return actual
    if let some oid := findObject context.design context.owner id then return context.design.objects[oid.index]!.subtype
  let library := context.design.program.behavior.library
  let sid := expression.subtype.getD (library.types[expression.type.index]!).firstSubtype
  let subtype ← concrete context sid none
  if subtype.indices.isEmpty then
    if let .call (.declaration id) args := expression.term then
      if let .array .. := library.types[expression.type.index]!.shape then
        let .callable signature ← Behavior.binding library id | fail expression.origin "invalid call"
        if signature.primitive == some "&" then
          let .array [index] _ := library.types[expression.type.index]!.shape
            | fail expression.origin "invalid concatenation result"
          let some range := (← concrete context index none).scalarRange
            | fail expression.origin "missing concatenation index range"
          let .array xs ← eval context expression | fail expression.origin "expected concatenation"
          let right ← if xs.isEmpty then do
              let some arg := args.getLast? | fail expression.origin "missing right operand"
              pure (← expressionSubtype context arg).indices
            else pure []
          let result ← liftM (concatenationBounds range xs.length right expression.origin)
          return {subtype with indices := [result]}
        if signature.primitive.any isPredefinedShift && library.names.declarations[id.index]!.predefined then
          if let arg :: _ := args then
            return {subtype with indices := (← expressionSubtype context arg).indices}
        if let some out ← arithmeticCall context expression id args then
          return {subtype with indices := arithmeticIndices expression.type out}
        if signature.pure_ && signature.primitive.isNone then
          let (result, frame) ← functionResult context id args (← args.mapM (eval context)) expression.origin
          return {subtype with indices := (← expressionSubtype frame result).indices}
    -- A cast without an explicit constraint preserves the operand range.
    if let .convert _ arg := expression.term then
      return {subtype with indices := (← expressionSubtype context arg).indices}
    if let .qualify _ arg := expression.term then
      return {subtype with indices := (← expressionSubtype context arg).indices}
  if subtype.indices.isEmpty && Builtin.numericVector expression.type then
    -- Infer bounds for objects declared with an open numeric subtype.
    -- The strength conversions delegate to STD_LOGIC_1164's 1-based arrays.
    if let .call (.declaration id) _ := expression.term then
      if let .callable signature ← Behavior.binding library id then
        if let some op := signature.primitive then
          if op != "&" then
            let .array xs ← eval context expression | fail expression.origin "expected a numeric vector"
            return {subtype with indices := [numericBounds op xs.length]}
  -- A resolver receives an anonymous vector in the index subtype's direction.
  if subtype.indices.isEmpty then
    if let .literal (.array values) := expression.term then
      if let .array [index] _ := library.types[expression.type.index]!.shape then
        let some range := (← concrete context index none).scalarRange
          | fail expression.origin "resolver index subtype has no bounds"
        let some left := rank? range.left | fail expression.origin "invalid resolver index"
        let distance := Int.ofNat values.length - 1
        let last := if range.direction == .to then left + distance else left - distance
        if values.length > range.length.getD 0 then fail expression.origin "too many sources for resolver"
        let right := match range.left with
          | .enumeration _ => Value.enumeration last.toNat
          | _ => Value.number (Rat.ofInt last)
        return {subtype with indices := [{range with right}]}
  return subtype

private partial def concrete (context : EvaluationContext) (sid : SubtypeId) (inferred : Option SubtypeInstance)
    (deferIndices := false) : EvalM SubtypeInstance := do
  tick {}
  let library := context.design.program.behavior.library
  let source ← Behavior.subtype library sid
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
  match (library.types[source.base.index]!).shape with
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
  | .assignVariable target value =>
    -- A record field assignment updates just its owning local. Rebuild
    -- enclosing records from the inside out without changing the caller.
    let mut root := target
    let mut updated ← eval context value
    for _ in [:1024] do
      let .field parent field := root.term | break
      let .record values ← eval context parent | fail statement.origin "expected a record variable"
      let library := context.design.program.behavior.library
      let .record fields := library.types[parent.type.index]!.shape | fail statement.origin "invalid record type"
      let some i := fields.findIdx? (·.1 == field) | fail statement.origin "unknown record field"
      unless i < values.length do fail statement.origin "missing record field value"
      updated := .record (values.set i updated)
      root := parent
    let .reference id := root.term | fail statement.origin "elaboration assignment requires a local variable"
    if !context.locals.any (fun (key,_) => key == id) then fail statement.origin "elaboration function cannot modify an external object"
    return (.normal,{context with locals := context.locals.map (fun (key,old) => (key,if key == id then updated else old))})
  | .branch condition yes no => execute context (if ← boolean (← eval context condition) condition.origin then yes else no)
  | .case_ selector alternatives =>
    let value ← eval context selector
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
  | .assert_ condition _ _ =>
    if !(← boolean (← eval context condition) condition.origin) then fail statement.origin "assertion failed during elaboration function evaluation"
    return (.normal,context)
  | .report .. => return (.normal,context)
  | _ => fail statement.origin "statement is not executable in an elaboration-time pure function"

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

def evaluate (design : Design) (owner : InstanceId) (expression : Expr) : Result Value := do
  return (← (eval {design,owner} expression).run design.limits.evaluationFuel).1

def specialize (design : Design) (owner : InstanceId) (subtype : SubtypeId) (inferred : Option SubtypeInstance := none) : Result SubtypeInstance := do
  return (← (concrete {design,owner} subtype inferred).run design.limits.evaluationFuel).1

/-- Specialize an array's element subtype while leaving frame-dependent
index expressions to the sequential evaluator. -/
def arrayTemplate (design : Design) (owner : InstanceId) (sid : SubtypeId) : Result SubtypeInstance := do
  return (← (concrete {design,owner} sid none true).run design.limits.evaluationFuel).1

def inferExpressionSubtype (design : Design) (owner : InstanceId) (expression : Expr) : Result SubtypeInstance := do
  return (← (expressionSubtype {design,owner} expression).run design.limits.evaluationFuel).1

def initialDefault (design : Design) (owner : InstanceId) (subtype : SubtypeInstance) : Result (Option Value) := do
  return (← (defaultValue {design,owner} subtype).run design.limits.evaluationFuel).1

def evaluateBounds (design : Design) (owner : InstanceId) (range : DiscreteRange) : Result Bounds := do
  return (← (bounds {design,owner} range).run design.limits.evaluationFuel).1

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
