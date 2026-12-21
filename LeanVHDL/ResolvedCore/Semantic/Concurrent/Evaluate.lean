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

/-- Lexical lookup never follows the hierarchy parent of a bound entity. -/
def findObject (design : Design) (owner : InstanceId) (declaration : DeclId) : Option ObjectId := Id.run do
  let mut current := some owner
  for _ in [:design.instances.size+1] do
    let some id := current | return none
    let some inst := design.instances[id.index]? | return none
    if let some object := inst.objects.find? (fun oid => (design.objects[oid.index]?).any (·.declaration == declaration)) then return some object
    current := inst.lexicalParent
  return none

def typeIdentity (design : Design) (owner : InstanceId) (type : TypeId) : TypeIdentity := Id.run do
  let library := design.program.behavior.library
  let some declaration := (library.types[type.index]?).bind (·.declaration) | return {template := type}
  let some declaration := library.names.declarations[declaration.index]? | return {template := type}
  let mut current := some owner
  for _ in [:design.instances.size+1] do
    let some id := current | break
    let some inst := design.instances[id.index]? | break
    if inst.scopes.contains declaration.scope then return {template := type, owner := some id}
    current := inst.lexicalParent
  return {template := type}

structure EvaluationContext where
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

private inductive Flow where
  | normal | return_ (value : Value) | next_ (loop : ScopeId) | exit_ (loop : ScopeId)
  deriving Inhabited

mutual
private partial def eval (context : EvaluationContext) (expression : Expr) : EvalM Value := do
  tick expression.origin
  let library := valueLibrary context
  if let some value := staticValue library expression then return value
  match expression.term with
  | .reference id =>
    if let some (_,value) := context.locals.find? (fun (key,_) => key == id) then return value
    if let some oid := findObject context.design context.owner id then
      if let some value := context.design.objects[oid.index]!.initial then return value
    if let some (.object object) := library.bindings[id.index]?.join then
      if object.class_ == .constant then
        if let some value := object.initial then return ← eval context value
    fail expression.origin "object has no elaboration-time value"
  | .call callee args =>
    let values ← args.mapM (eval context)
    match callee with
    | .primitive op =>
      let some result := evalOperation library op (args.head?.map (·.type) |>.getD expression.type) expression.type values
        | fail expression.origin "predefined operation has no elaboration-time value"
      return result
    | .declaration id =>
      let .callable callable ← Behavior.binding library id | fail expression.origin "callee is not a function"
      if let some op := callable.primitive then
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
          | .error message => fail expression.origin s!"NUMERIC_STD.{op}: {message}"
        let some result := evalOperation library op domain expression.type values
          | fail expression.origin "history-dependent or invalid operation in elaboration expression"
        return result
      if !callable.pure_ then fail expression.origin "impure elaboration function evaluation is not implemented"
      let some body := context.design.program.behavior.bodyFor? id
        | fail expression.origin "function body is unavailable during elaboration"
      let .subprogram bodyId := body.owner | fail expression.origin "invalid function body owner"
      let .callable signature ← Behavior.binding library bodyId | fail expression.origin "function body has no profile"
      let mut calleeContext := {context with locals := [], arrays := []}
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
      let (flow,_) ← execute calleeContext body.statements
      let .return_ value := flow | fail expression.origin "elaboration function completed without a return value"
      return value
  | .checkSubtype _ value | .qualify _ value => eval context value
  | .convert target value => return convertValue library target (← eval context value)
  | .aggregate items =>
    let values ← items.mapM (fun item => eval context item.value)
    match (library.types[expression.type.index]!).shape with
    | .record _ => return .record values
    | .array [_] _ =>
      if items.all (·.choices.isEmpty) then return .array values
      let some sid := expression.subtype | fail expression.origin "named aggregate requires constrained bounds"
      let subtype ← concrete context sid none
      let [bounds] := subtype.indices | fail expression.origin "named aggregate needs one dimension"
      let some length := bounds.length | fail expression.origin "invalid aggregate bounds"
      if length > context.design.limits.maxLeaves then fail expression.origin "aggregate exceeds elaboration resource bound"
      -- Positional associations start at the left bound in either direction.
      -- The analyzer permits only a final others after a positional prefix.
      let positional := (items.takeWhile (·.choices.isEmpty)).length
      if positional > 0 then
        if positional > length then fail expression.origin "too many positional elements in aggregate"
        let some fill := values.getLast? | fail expression.origin "missing others element"
        return .array (values.take positional ++ List.replicate (length - positional) fill)
      let some left := rank? bounds.left | fail expression.origin "invalid aggregate index"
      let mut result := []
      for offset in [:length] do
        let index := if bounds.direction == .to then left+(offset : Int) else left-(offset : Int)
        let mut chosen := none
        let mut otherwise := none
        for (item,value) in items.zip values do
          for choice in item.choices do
            if choice == .others then otherwise := some value
            else if ← choiceMatches context index choice then chosen := some value
        let some value := chosen.orElse (fun _ => otherwise) | fail expression.origin "aggregate has an uncovered element"
        result := result ++ [value]
      return .array result
    | _ => fail expression.origin "unsupported elaboration aggregate"
  | .field record field =>
    let .record values ← eval context record | fail expression.origin "field selection on non-record"
    let .record fields := (library.types[record.type.index]!).shape | fail expression.origin "invalid record type"
    let some (_,position) := fields.zipIdx.find? (fun ((id,_),_) => id == field) | fail expression.origin "record field is absent"
    let some value := values[position]? | fail expression.origin "record value is incomplete"
    return value
  | .index array indices =>
    let [index] := indices | fail expression.origin "multidimensional constant indexing is not implemented"
    let .array values ← eval context array | fail expression.origin "indexing a non-array value"
    let subtype ← expressionSubtype context array
    let [bounds] := subtype.indices | fail expression.origin "index requires one constrained dimension"
    let some left := rank? bounds.left | fail expression.origin "invalid index bounds"
    let some index := rank? (← eval context index) | fail expression.origin "invalid index value"
    let position := if bounds.direction == .to then index-left else left-index
    if position < 0 then fail expression.origin "array index is out of range"
    let some value := values[position.toNat]? | fail expression.origin "array index is out of range"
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

private partial def bounds (context : EvaluationContext) (range : DiscreteRange) : EvalM Bounds := do
  let mut direction := range.direction
  if let some key := range.directionOf then
    let some actual := (context.arrays.lookup key).bind (·.indices.head?)
      | fail range.left.origin "formal RANGE lacks actual bounds"
    if actual.direction == .downto then
      direction := if direction == .to then .downto else .to
  return {left := ← eval context range.left, right := ← eval context range.right, direction}

private partial def expressionSubtype (context : EvaluationContext) (expression : Expr) : EvalM SubtypeInstance := do
  if let .checkSubtype _ value := expression.term then return ← expressionSubtype context value
  if let .reference id := expression.term then
    if let some actual := context.arrays.lookup id then return actual
    if let some oid := findObject context.design context.owner id then return context.design.objects[oid.index]!.subtype
  let library := context.design.program.behavior.library
  let sid := expression.subtype.getD (library.types[expression.type.index]!).firstSubtype
  let subtype ← concrete context sid none
  if subtype.indices.isEmpty && Builtin.logicArray expression.type then
    -- A cast without an explicit constraint preserves the operand range.
    if let .convert _ arg := expression.term then
      return {subtype with indices := (← expressionSubtype context arg).indices}
    if let .qualify _ arg := expression.term then
      return {subtype with indices := (← expressionSubtype context arg).indices}
    -- Infer bounds for objects declared with an open numeric subtype.
    -- The strength conversions delegate to STD_LOGIC_1164's 1-based arrays.
    if let .call (.declaration id) _ := expression.term then
      if let .callable signature ← Behavior.binding library id then
        if let some op := signature.primitive then
          if Builtin.numericVector expression.type && op != "&" then
            let .array xs ← eval context expression | fail expression.origin "expected a numeric vector"
            let size := xs.length
            let range : Bounds :=
              if ["to_x01", "to_x01z", "to_ux01"].contains op then
                {left := .number 1, right := .number size, direction := .to}
              else if size == 0 then {left := .number 0, right := .number 1, direction := .downto}
              else {left := .number (size - 1), right := .number 0, direction := .downto}
            return {subtype with indices := [range]}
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

private partial def concrete (context : EvaluationContext) (sid : SubtypeId) (inferred : Option SubtypeInstance) : EvalM SubtypeInstance := do
  tick {}
  let library := context.design.program.behavior.library
  let source ← Behavior.subtype library sid
  let mut result : SubtypeInstance := {template := sid, type := typeIdentity context.design context.owner source.base, resolved := source.resolution.isSome}
  match source.constraint with
  | .scalar range => result := {result with scalarRange := some (← bounds context range)}
  | .array ranges =>
    let mut indices := []
    for (range,position) in ranges.zipIdx do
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
  | .return_ (some expression) => return (.return_ (← eval context expression),context)
  | .assignVariable target value =>
    let .reference id := target.term | fail statement.origin "elaboration function assignment requires a calleeContext variable name"
    if !context.locals.any (fun (key,_) => key == id) then fail statement.origin "elaboration function cannot modify an external object"
    let value ← eval context value
    return (.normal,{context with locals := context.locals.map (fun (key,old) => (key,if key == id then value else old))})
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
