/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Behavior.Matching
import LeanVHDL.ResolvedCore.Semantic.Validate

/-!
# Sequential statement and effect checks

The behavior validator checks typed statements in the context of their process or
subprogram. It checks writable targets, waveform delays, case coverage, loop control and
return values.

Some restrictions depend on the call chain. For example, a process with a sensitivity list
can violate the suspension rules by calling a procedure that waits.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Behavior

private def require (ok : Bool) (message : String) (origin : Origin := {}) : Result Unit :=
  if ok then .ok () else errorAt origin .invalidCore message

def binding (library : Library) (id : DeclId) : Result Binding :=
  match library.bindings[id.index]?.join with
  | some value => .ok value
  | none => errorAt {} .invalidCore "missing behavior declaration binding"

def subtype (library : Library) (id : SubtypeId) : Result Subtype :=
  match library.subtypes[id.index]? with
  | some value => .ok value
  | none => errorAt {} .invalidCore "missing behavior subtype"

private def scope (library : Library) (id : ScopeId) : Result Names.Scope :=
  match library.names.scopes[id.index]? with
  | some value => .ok value
  | none => errorAt {} .invalidCore "missing behavior scope"

/-- Class and root declaration of an assignable name. Access-designated objects
are variables even when the access value itself is a constant. -/
def targetInfo (library : Library) : Nat → Expr → Result (ObjectClass × Option DeclId)
  | 0, expr => errorAt expr.origin .invalidCore "target exceeds validation depth"
  | fuel+1, expr => do
    match expr.term with
    | .reference id =>
      let .object object ← binding library id | errorAt expr.origin .typeMismatch "target is not an object"
      return (object.parameterClass.getD object.class_, some id)
    | .field parent _ | .index parent _ | .slice parent _ | .arrayView _ parent | .checkSubtype _ parent => targetInfo library fuel parent
    | .dereference _ => return (.variable, none)
    | _ => errorAt expr.origin .typeMismatch "target must be an object name"

/-- Check the class and access mode of a single writable name. -/
private def checkName (library : Library) (expected : ObjectClass) (expr : Expr) : Result Unit := do
  let (class_, root) ← targetInfo library 1024 expr
  if class_ != expected then errorAt expr.origin .typeMismatch "assignment has the wrong target object class"
  if let some id := root then
    let .object object ← binding library id | errorAt expr.origin .invalidCore "missing assignment object"
    let declaration ← library.names.getDeclaration id
    if object.signalKind == .implicitGuard then
      errorAt expr.origin .typeMismatch "the implicit GUARD signal cannot have a source"
    if (declaration.kind == .port || declaration.kind == .parameter) && object.mode == .in_ then
      errorAt expr.origin .typeMismatch "an input interface object is not writable"

/-- The selected signal determines the default mode, including when a
formal parameter denotes an actual with a different declaration class.
An input port accepts an effective override even though it has no driver. -/
def forceMode (library : Library) (target : Expr) (explicit : Option PortMode) : Result PortMode := do
  let (.signal, some id) ← targetInfo library 1024 target
    | errorAt target.origin .typeMismatch "force and release require a signal name"
  let .object obj ← binding library id | errorAt target.origin .invalidCore "missing force target"
  let decl ← library.names.getDeclaration id
  let interface := decl.kind == .port || decl.kind == .parameter
  let mode := explicit.getD (if interface && obj.mode != .in_ then .out else .in_)
  unless mode == .in_ || mode == .out do
    errorAt target.origin .invalidCore "invalid force mode"
  if mode == .out && decl.kind == .port && obj.mode == .in_ then
    errorAt target.origin .typeMismatch "cannot force or release out on an input port"
  if target.term != .reference id then
    if let some (.function_ _) := (← subtype library obj.subtype).resolution then
      errorAt target.origin .typeMismatch "cannot force or release a member of a resolved composite signal"
  return mode

/-- Translate an alias index through each enclosing view. A slice preserves
the index labels of its prefix. A constrained alias changes them by position.
The resulting index is in the root object's coordinate system. -/
private def originalIndex (library : Library) : Nat → Expr → Int → Result Int
  | 0, e, _ => errorAt e.origin .invalidCore "alias exceeds validation depth"
  | fuel + 1, e, index => do
    match e.term with
    | .slice base _ => originalIndex library fuel base index
    | .arrayView _ base =>
      let endpoint (expr : Expr) : Result (Int × Direction) := do
        let some (.array [some range]) := (attributeSubtype library (.value expr)).map Subtype.constraint
          | errorAt expr.origin .typeMismatch "alias target needs locally static bounds"
        let some left := staticValue library range.left >>= rank?
          | errorAt expr.origin .typeMismatch "alias target needs locally static bounds"
        return (left, range.direction)
      let (start, direction) ← endpoint e
      let (first, original) ← endpoint base
      let offset := if direction == .to then index - start else start - index
      originalIndex library fuel base (if original == .to then first + offset else first - offset)
    | _ => return index

/-- Selecting an element of an aliased slice narrows the existing axis. -/
private def sliceAxis : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e => match e.term with
    | .slice .. => true
    | .arrayView _ base => sliceAxis fuel base
    | _ => false

/-- A locally static path uses one closed interval per index or slice,
and a singleton declaration ID for a record field. Paths are compared
only under a common declaration, where each level has the same type. -/
private def targetPath (library : Library) : Nat → Expr → Result (List (Int × Int))
  | 0, e => errorAt e.origin .invalidCore "target exceeds validation depth"
  | fuel + 1, e => do
    let rank (v : Expr) : Result Int := do
      if v.staticness != .local then errorAt v.origin .typeMismatch "target must be a locally static name"
      let some n := staticValue library v >>= rank?
        | errorAt v.origin .unsupported "cannot evaluate static target index"
      return n
    match e.term with
    | .reference _ => return []
    | .arrayView _ base | .checkSubtype _ base => targetPath library fuel base
    | .field base field =>
      return (← targetPath library fuel base) ++ [(Int.ofNat field.index, Int.ofNat field.index)]
    | .index base indices =>
      let points ← indices.mapM fun v => do
        let i ← originalIndex library fuel base (← rank v)
        return (i, i)
      -- A slice keeps the parent index labels. Selecting part of a
      -- slice narrows that axis instead of introducing a new dimension.
      let path ← targetPath library fuel base
      return (if sliceAxis fuel base then path.dropLast else path) ++ points
    | .slice base range =>
      let a ← rank range.left
      let b ← rank range.right
      let left ← originalIndex library fuel base a
      let right ← originalIndex library fuel base b
      let empty := if range.direction == .to then a > b else a < b
      let interval := if empty then (1, 0) else (min left right, max left right)
      let path ← targetPath library fuel base
      return (if sliceAxis fuel base then path.dropLast else path) ++ [interval]
    | _ => errorAt e.origin .typeMismatch "target must be a locally static name"

/-- Names in the positional order of the assigned value. Analysis has
already ordered named choices by field declaration or index direction. -/
def destinations (target : Expr) : List Expr := actualParts target

/-- Distinct leaves may share a root variable. Reject any common
subelement, including a whole object paired with one of its fields. -/
def checkTarget (library : Library) (expected : ObjectClass) (expr : Expr) : Result Unit := do
  let .aggregate _ := expr.term | return ← checkName library expected expr
  let mut seen : List (DeclId × List (Int × Int)) := []
  for part in destinations expr do
    checkName library expected part
    let some id := denotedObject part
      | errorAt part.origin .typeMismatch "expected a target name"
    let path ← targetPath library 1024 part
    if path.any (fun (l, h) => h < l) then continue
    for (root, previous) in seen do
      if root == id && (path.zip previous).all (fun ((a,b),(c,d)) => a ≤ d && c ≤ b) then
        errorAt part.origin .typeMismatch "overlapping aggregate targets"
    seen := (id, path) :: seen

private def expression (library : Library) (type : TypeId) (expr : Expr) : Result Unit := do
  validateExpression library 1024 expr
  require (expr.type == type) "statement expression nominal type mismatch" expr.origin

private def nonnegativeTime (library : Library) (expr : Expr) : Result Unit := do
  expression library Builtin.time expr
  if let some (.number value) := staticValue library expr then
    require (value ≥ 0) "negative statement delay or timeout" expr.origin

private def signalName (library : Library) (expr : Expr) : Result Unit := do
  validateExpression library 1024 expr
  if isImplicitSignal expr then return ()
  if !staticName 1024 expr then
    errorAt expr.origin .typeMismatch "a sensitivity list requires a static signal name"
  require ((← targetInfo library 1024 expr).1 == .signal) "sensitivity expression is not a signal name" expr.origin

private def validateWaveform (library : Library) (target : Expr) (mode : DelayMode) (waveform : Waveform) : Result Unit := do
  let rejection := match mode with | .inertial value => value | _ => none
  if let some time := rejection then nonnegativeTime library time
  match waveform with
  | .unaffected => pure ()
  | .transactions elements =>
    require (!elements.isEmpty) "empty transaction waveform" target.origin
    let mut previous : Option Rat := none
    for element in elements do
      if let some value := element.value then expression library target.type value
      else
        for part in destinations target do
          let (_,root) ← targetInfo library 1024 part
          require (root.any (fun id => (library.signalKind id).guarded)) "null transactions require guarded signals" part.origin
      if let some time := element.after then nonnegativeTime library time
      let time := element.after.map (staticValue library) |>.getD (some (.number 0))
      let current := match time with | some (.number value) => some value | _ => none
      if let some before := previous then
        if let some now := current then require (now > before) "waveform delays are not strictly increasing" target.origin
      previous := current
    if let some reject := rejection then
      if let some (.number duration) := staticValue library reject then
        let first := elements.head!.after.map (staticValue library) |>.getD (some (.number 0))
        if let some (.number time) := first then require (duration ≤ time) "rejection exceeds first transaction delay" reject.origin

private structure Context where
  result : Option SubtypeId := none
  subprogram : Bool := false
  waits : Bool := true
  loops : List ScopeId := []
  scope : ScopeId

private def validateCall (library : Library) (id : DeclId) (args : List Expr) : Result Unit := do
  let .callable signature ← binding library id | errorAt {} .invalidCore "procedure call has no callable binding"
  require signature.result.isNone "function used as a procedure"
  require (signature.parameters.length == args.length) "procedure arity mismatch"
  for (formal,arg) in signature.parameters.zip args do
    let base := (← subtype library formal.subtype).base
    let destination := if formal.class_ == .variable && formal.mode != .out then
        parameterDestination arg else arg
    if let some conversion := arg.copyOut then
      let some key := formal.declaration | errorAt arg.origin .invalidCore "missing formal"
      let input : Expr := {type := base, subtype := some formal.subtype, term := .reference key}
      require (formal.class_ == .variable && formal.mode != .in_ &&
        (outputConversion? library conversion input destination.type).isSome)
        "invalid parameter conversion" arg.origin
    expression library (if arg.copyOut.isSome && formal.mode == .out then destination.type else base) arg
    if formal.class_ == .signal && formal.mode == .in_ && isImplicitSignal arg then continue
    if formal.class_ == .variable && formal.mode == .in_ &&
        formal.defaultValue == some arg then continue
    if [.signal, .variable, .file].contains formal.class_ then
      for part in actualParts destination do
        if formal.class_ == .signal && !staticName 1024 part then
          errorAt part.origin .typeMismatch "a signal actual must be a static signal name"
        require ((← targetInfo library 1024 part).1 == formal.class_)
          "procedure actual/formal object class mismatch" part.origin
    if formal.mode != .in_ then checkTarget library formal.class_ destination

private def validateChoice (library : Library) (type : TypeId) : Choice → Result Unit
  | .value value => do
    expression library type value
    require (value.staticness == .local) "case choice is not locally static" value.origin
  | .range range => do
    expression library type range.left
    expression library type range.right
    require (range.left.staticness == .local && range.right.staticness == .local) "case range is not locally static" range.left.origin
  | .others => .ok ()
  | .field _ => errorAt {} .invalidCore "record field used as a case choice"

/-- Interval checks avoid enumerating the (potentially very large) integer domain. -/
private def caseCoverage (library : Library) (selector : Expr) (alternatives : List Alternative) : Result Unit := do
  let mut others := false
  let mut intervals : List (Int × Int) := []
  let mut arrayValues : List Value := []
  let isDiscrete := discrete library selector.type
  for (alternative,position) in alternatives.zipIdx do
    for choice in alternative.choices do
      if let .others := choice then
        require (!others && alternative.choices.length == 1 && position+1 == alternatives.length) "others must occur alone in the final case alternative" selector.origin
        others := true
      else if isDiscrete then
        let interval ← match choice with
          | .value value =>
            let some n := staticValue library value >>= rank? | errorAt value.origin .invalidCore "case choice has no static discrete value"
            pure (some (n,n))
          | .range range =>
            let some a := staticValue library range.left >>= rank? | errorAt selector.origin .invalidCore "case bound has no static discrete value"
            let some b := staticValue library range.right >>= rank? | errorAt selector.origin .invalidCore "case bound has no static discrete value"
            pure (if range.direction == .to then if a ≤ b then some (a,b) else none else if b ≤ a then some (b,a) else none)
          | _ => errorAt selector.origin .invalidCore "invalid discrete case choice"
        if let some (a,b) := interval then
          require (!intervals.any (fun (c,d) => a ≤ d && c ≤ b)) "overlapping case choices" selector.origin
          intervals := intervals ++ [(a,b)]
      else
        let .value value := choice | errorAt selector.origin .invalidCore "array case choices must be values"
        let some value := staticValue library value | errorAt selector.origin .invalidCore "array case choice has no static value"
        require (!arrayValues.contains value) "duplicate array case choices" selector.origin
        arrayValues := value :: arrayValues
  if !isDiscrete then
    if others then return
    let some sid := selector.subtype | errorAt selector.origin .unsupported "array case requires constrained bounds"
    let .array [some range] := (← subtype library sid).constraint | errorAt selector.origin .unsupported "array case requires one constrained dimension"
    let some length := rangeLength library range | errorAt selector.origin .unsupported "array case bounds must be locally static"
    let some type := library.types[selector.type.index]? | errorAt selector.origin .invalidCore "missing case type"
    let .array [_] element := type.shape | errorAt selector.origin .invalidCore "invalid array case type"
    let elementType := (← subtype library element).base
    let some type := library.types[elementType.index]? | errorAt selector.origin .invalidCore "missing array element type"
    let .enumeration literals := type.shape | errorAt selector.origin .unsupported "finite array case coverage requires enumeration elements"
    if length > 100000 then errorAt selector.origin .unsupported "array case coverage exceeds resource bound"
    require (arrayValues.length == literals.length ^ length) "array case alternatives do not cover the domain" selector.origin
    return
  let context : Option Subtype ← selector.subtype.mapM (subtype library)
  let domain ← match context.map (fun (s : Subtype) => s.constraint) with
    | some (.scalar range) =>
      if others && (range.left.staticness != .local || range.right.staticness != .local) then return
      let some a := staticValue library range.left >>= rank? | errorAt selector.origin .unsupported "case domain is not locally static"
      let some b := staticValue library range.right >>= rank? | errorAt selector.origin .unsupported "case domain is not locally static"
      pure (if range.direction == .to then (a,b) else (b,a))
    | _ =>
      match (library.types[selector.type.index]?).map NominalType.shape with
      | some (.enumeration literals) => pure ((0 : Int), (literals.length : Int)-1)
      | _ =>
        if others then return
        errorAt selector.origin .unsupported "case domain requires a constrained selector subtype or others"
  unless intervals.all (fun (a,b) => domain.1 ≤ a && b ≤ domain.2) do
    errorAt selector.origin .typeMismatch "case choice outside the selector subtype"
  if others then return
  require (intervals.foldl (fun size (a,b) => size + (b-a+1).toNat) 0 == (domain.2-domain.1+1).toNat) "case alternatives do not cover the selector subtype" selector.origin

/-- A waveform driver must belong to a containing process or be supplied
through a signal parameter. Passing an output signal on to another procedure
has the same restriction as assigning it directly. -/
private def checkDriverScope (library : Library) (context : Context) (target : Expr) :
    Result Unit := do
  unless context.subprogram do return
  let mut current := some context.scope
  for _ in [:library.names.scopes.size] do
    let some id := current | break
    let region ← scope library id
    if region.kind == .process_ then return
    current := region.parent
  for part in destinations target do
    let some root := denotedObject part | errorAt part.origin .typeMismatch "missing signal target"
    unless (← library.names.getDeclaration root).kind == .parameter do
      errorAt part.origin .typeMismatch "signal driver outside a process requires a formal parameter"

private def validateStatements (library : Library) : Nat → Context → List Statement → Result Unit
  | 0, _, _ => errorAt {} .invalidCore "statement exceeds validation depth"
  | fuel+1, context, statements => do
    for statement in statements do
      if let some label := statement.label then
        let declaration ← library.names.getDeclaration label
        require (declaration.kind == .label && declaration.scope == context.scope) "statement label has wrong owner" statement.origin
      match statement.node with
      | .null_ => pure ()
      | .assignVariable target value =>
        if library.types[target.type.index]?.any (·.shape matches .protected_ ..) then
          errorAt target.origin .typeMismatch "a protected object cannot be assigned"
        validateExpression library 1024 target
        checkTarget library .variable target
        expression library target.type value
      | .assignSignal target mode waveform =>
        validateExpression library 1024 target
        checkTarget library .signal target
        checkDriverScope library context target
        validateWaveform library target mode waveform
      | .force target mode value =>
        validateExpression library 1024 target
        discard (forceMode library target mode)
        expression library target.type value
      | .release target mode =>
        validateExpression library 1024 target
        discard (forceMode library target mode)
      | .branch condition yes no =>
        expression library Builtin.boolean condition
        validateStatements library fuel context yes
        validateStatements library fuel context no
      | .case_ matching selector alternatives =>
        validateExpression library 1024 selector
        unless discrete library selector.type do
          let some (.array [_] element) := (library.types[selector.type.index]?).map NominalType.shape
            | errorAt selector.origin .typeMismatch "case requires a discrete type or a character array"
          let base := (← subtype library element).base
          let some (.enumeration literals) := (library.types[base.index]?).map NominalType.shape
            | errorAt selector.origin .typeMismatch "case array elements must have a character type"
          unless literals.any (fun literal => literal matches .characterLiteral _) do
            errorAt selector.origin .typeMismatch "case array elements must have a character type"
        require (!alternatives.isEmpty) "case has no alternatives" statement.origin
        if matching then discard (Matching.compile library selector alternatives)
        else caseCoverage library selector alternatives
        for alternative in alternatives do
          require (!alternative.choices.isEmpty) "case alternative has no choices" statement.origin
          for choice in alternative.choices do validateChoice library selector.type choice
          validateStatements library fuel context alternative.statements
      | .loop_ scope scheme body =>
        let region ← Behavior.scope library scope
        require (region.kind == .loop_ && region.parent == some context.scope) "loop scope mismatch" statement.origin
        match scheme with
        | .forever => pure ()
        | .while_ condition => expression library Builtin.boolean condition
        | .for_ parameter range =>
          let declaration ← library.names.getDeclaration parameter
          let .object object ← binding library parameter | errorAt statement.origin .invalidCore "loop parameter has no object"
          require (declaration.kind == .loopParameter && declaration.scope == scope && object.class_ == .loopParameter) "invalid loop parameter" statement.origin
          let type := (← subtype library object.subtype).base
          require (discrete library type) "non-discrete loop parameter" statement.origin
          -- The bounds of an implicit integer subtype can be universal integers.
          validateExpression library 1024 range.left
          validateExpression library 1024 range.right
          require (range.left.type == range.right.type && (range.left.type == type || (integral library type && range.left.type == Builtin.universalInteger))) "loop range/type mismatch" statement.origin
        validateStatements library fuel {context with scope, loops := scope :: context.loops} body
      | .next_ loop condition | .exit_ loop condition =>
        require (context.loops.contains loop) "next/exit does not name an enclosing loop" statement.origin
        if let some condition := condition then expression library Builtin.boolean condition
      | .return_ value =>
        require context.subprogram "return outside a subprogram" statement.origin
        match context.result, value with
        | some sid, some value => expression library (← subtype library sid).base value
        | none, none => pure ()
        | _, _ => errorAt statement.origin .invalidCore "return expression does not match the subprogram kind"
      | .wait signals condition timeout =>
        require context.waits "wait is not permitted in this context" statement.origin
        for signal in signals do signalName library signal
        if let some condition := condition then expression library Builtin.boolean condition
        if let some timeout := timeout then nonnegativeTime library timeout
      | .assert_ condition message severity =>
        expression library Builtin.boolean condition
        if let some message := message then expression library Builtin.string message
        if let some severity := severity then expression library Builtin.severity severity
      | .report message severity =>
        expression library Builtin.string message
        if let some severity := severity then expression library Builtin.severity severity
      | .call id args =>
        validateReceiver library statement.receiver id statement.origin
        validateCall library id args
        if let .callable signature ← binding library id then
          for (formal, actual) in signature.parameters.zip args do
            if formal.class_ == .signal && formal.mode != .in_ then
              checkDriverScope library context actual

/-- Direct and transitive suspension effects of procedure calls. -/
private def effects : Nat → List Statement → Bool × List DeclId
  | 0, _ => (true, [])
  | fuel+1, statements => statements.foldl (fun (waiting,calls) statement =>
    let child := match statement.node with
      | .wait .. => (true, [])
      | .call id _ => (false, [id])
      | .branch _ yes no => let a := effects fuel yes; let b := effects fuel no; (a.1 || b.1, a.2 ++ b.2)
      | .case_ _ _ alternatives => alternatives.foldl (fun (acc : Bool × List DeclId) (a : Alternative) => let e := effects fuel a.statements; (acc.1 || e.1, acc.2 ++ e.2)) (false,[])
      | .loop_ _ _ body => effects fuel body
      | _ => (false, [])
    (waiting || child.1, calls ++ child.2)) (false, [])

private def suspends (program : Program) : Nat → List DeclId → DeclId → Bool
  | 0, _, _ => true
  | fuel+1, visited, id =>
    if visited.contains id || nativeProcedure program.library id then false else
    match program.bodyFor? id with
    | none => true -- External/absent procedure bodies do not establish absence of waits.
    | some body => let effect := effects 1024 body.statements
                   effect.1 || effect.2.any (suspends program fuel (id :: visited))

/-- A passive entity process has no signal assignments, even inside a
nested branch or a procedure it calls. Visit each procedure at most once
along a call path, including cycles between mutually recursive procedures. -/
def checkPassive (program : Program) (statements : List Statement) : Result Unit := do
  let rec visit : Nat → List DeclId → List Statement → Result Unit
    | 0, _, _ => errorAt {} .unsupported "passive process check exceeds nesting limit"
    | fuel+1, seen, block => do
      for stmt in block do
        match stmt.node with
        | .assignSignal .. | .force .. | .release .. =>
          errorAt stmt.origin .typeMismatch "an entity statement must be passive"
        | .call id _ =>
          unless seen.contains id || nativeProcedure program.library id do
            let some body := program.bodyFor? id
              | errorAt stmt.origin .unsupported "cannot verify passivity without the procedure body"
            visit fuel (id :: seen) body.statements
        | .branch _ yes no =>
          visit fuel seen yes
          visit fuel seen no
        | .case_ _ _ alternatives =>
          for alternative in alternatives do visit fuel seen alternative.statements
        | .loop_ _ _ body => visit fuel seen body
        | _ => pure ()
  visit 1024 [] statements

/-- Names and calls referenced by an expression, including expressions
inside aggregate choices and selectors. -/
def expressionReferences : Nat → Expr → List DeclId
  | 0, _ => []
  | fuel+1, expr =>
    let refs := expressionReferences fuel
    match expr.term with
    | .reference id => [id]
    | .call callee args => (match callee with | .declaration id => [id] | _ => []) ++ args.flatMap refs
    | .dereference value | .field value _ | .arrayView _ value | .checkSubtype _ value | .qualify _ value | .convert _ value => refs value
    | .index value indices => refs value ++ indices.flatMap refs
    | .slice value range => refs value ++ refs range.left ++ refs range.right
    | .aggregate items => items.flatMap (fun item => refs item.value ++ item.choices.flatMap (fun c => match c with
      | .value value => refs value | .range range => refs range.left ++ refs range.right | _ => []))
    | .attribute_ base _ args => (match base with | .value value => refs value | _ => []) ++ args.flatMap refs
    | .allocate _ value => value.toList.flatMap refs
    | .literal _ | .nameOf .. => []

/-- Object and callable identities referenced by a statement list,
including functions in selectors, conversion functions and delays. -/
def statementReferences : Nat → List Statement → List DeclId
  | 0, _ => []
  | fuel+1, statements => statements.flatMap fun statement =>
    let refs := expressionReferences 1024
    let optionRefs := fun (value : Option Expr) => value.toList.flatMap refs
    match statement.node with
    | .assignVariable target value | .force target _ value => refs target ++ refs value
    | .assignSignal target mode waveform => refs target ++
      (match mode with | .inertial value => optionRefs value | _ => []) ++
      (match waveform with | .transactions elements => elements.flatMap (fun t => optionRefs t.value ++ optionRefs t.after) | _ => [])
    | .release target _ => refs target
    | .branch condition yes no => refs condition ++ statementReferences fuel yes ++ statementReferences fuel no
    | .case_ _ selector alternatives => refs selector ++ alternatives.flatMap (fun a => statementReferences fuel a.statements)
    | .loop_ _ scheme body => (match scheme with | .while_ condition => refs condition | .for_ _ r => refs r.left ++ refs r.right | _ => []) ++ statementReferences fuel body
    | .wait signals condition timeout => signals.flatMap refs ++ optionRefs condition ++ optionRefs timeout
    | .return_ value | .next_ _ value | .exit_ _ value => optionRefs value
    | .assert_ condition message severity => refs condition ++ optionRefs message ++ optionRefs severity
    | .report message severity => refs message ++ optionRefs severity
    | .call id args => id :: (args.flatMap refs ++ args.filterMap (·.copyOut))
    | .null_ => []

/-- Local initializers execute on each entry to a subprogram. -/
def initializers (library : Library) (body : Body) : List Expr :=
  library.names.scopes[body.scope.index]!.declarations.filterMap fun id => do
    let .object obj ← library.bindings[id.index]?.join | none
    guard (obj.class_ != .parameter)
    obj.initial

/-- Include calls that appear only in the declarative part. -/
def bodyReferences (library : Library) (body : Body) : List DeclId :=
  statementReferences 1024 body.statements ++
    (initializers library body).flatMap (expressionReferences 1024)

/-- Traverse a call graph once per body, sharing the visited set across
overloaded specifications and their completions. -/
def calledBodies (program : Program) (roots : List DeclId) : List Body := Id.run do
  let mut pending := roots
  let mut seen := []
  let mut result := []
  for _ in [:program.bodies.size+1] do
    if pending.isEmpty then break
    let batch := pending.eraseDups
    pending := []
    for id in batch do
      let some (.callable _) := program.library.bindings[id.index]?.join | continue
      let some body := program.bodyFor? id | continue
      if seen.contains body.scope then continue
      seen := body.scope :: seen
      result := body :: result
      pending := bodyReferences program.library body ++ pending
  return result

private def within (library : Library) (allowed : List ScopeId) (scope : ScopeId) : Bool := Id.run do
  let mut current := some scope
  for _ in [:library.names.scopes.size+1] do
    if let some scope := current then
      if allowed.contains scope then return true
      current := (library.names.scopes[scope.index]?).bind (·.parent)
  return false

private def validatePureReferences (program : Program) : Nat → List DeclId → List ScopeId → List DeclId → Result Unit
  | 0, _, _, _ => errorAt {} .invalidCore "purity analysis exceeds validation depth"
  | fuel+1, visited, allowed, refs => do
    for id in refs.eraseDups do
      match ← binding program.library id with
      | .object object =>
        if ![ObjectClass.constant, .generic_].contains object.class_ then
          let declaration ← program.library.names.getDeclaration id
          require (within program.library allowed declaration.scope) "pure function captures an external nonconstant object" declaration.origin
      | .callable signature =>
        if signature.result.isSome || nativeProcedure program.library id then require signature.pure_ "pure function calls an impure function"
        if !visited.contains id && signature.primitive.isNone then
          match program.bodyFor? id with
          | some body => validatePureReferences program fuel (id::visited) (body.scope::allowed) (bodyReferences program.library body)
          | none => require signature.result.isSome "pure function calls a procedure without an analyzed effect summary"
      | _ => pure ()

def validateProgram (program : Program) : Result Unit := do
  validateLibrary program.library
  require ((program.bodies.toList.map (·.scope)).eraseDups.length == program.bodies.size) "duplicate analyzed body"
  let required := program.library.index.regions.toList.filter (fun region => (View.child? .sequentialStatements region.tree).isSome && region.tree.kind? != some .loopStmt)
  require ((required.map (·.scope)).all (fun scope => program.bodies.any (·.scope == scope)) &&
    program.bodies.all (fun body => required.any (·.scope == body.scope))) "sequential body coverage mismatch"
  let pending := program.library.index.regions.toList.filterMap (fun region => if (View.child? .concurrentStatements region.tree).isSome then some region.scope else none)
  require (program.pendingConcurrent == pending) "pending concurrent regions mismatch"
  for body in program.bodies do
    let scope ← scope program.library body.scope
    let context ← match body.owner with
      | .process_ _ sensitivity =>
        require (scope.kind == .process_) "process body scope mismatch" body.origin
        if let .explicit signals := sensitivity then for signal in signals do signalName program.library signal
        if let some parent := scope.parent then
          if program.library.names.scopes[parent.index]!.kind == .entity then
            checkPassive program body.statements
            for called in calledBodies program (statementReferences 1024 body.statements) do
              checkPassive program called.statements
        pure ({scope := body.scope, waits := sensitivity == .absent} : Context)
      | .subprogram id =>
        let declaration ← program.library.names.getDeclaration id
        require (declaration.memberScope == some body.scope && [.function_, .procedure, .subprogramTemplate].contains declaration.kind) "subprogram body owner mismatch" body.origin
        let .callable signature ← binding program.library id | errorAt body.origin .invalidCore "body owner has no signature"
        let method := program.library.names.scopes[declaration.scope.index]!.kind == .protected_
        pure {scope := body.scope, result := signature.result, subprogram := true, waits := signature.result.isNone && !method}
    validateStatements program.library 1024 context body.statements
    if let .subprogram id := body.owner then
      let .callable signature ← binding program.library id | errorAt body.origin .invalidCore "missing subprogram binding"
      if signature.result.isSome && signature.pure_ then
        validatePureReferences program (program.bodies.size+1) [id] [body.scope] (bodyReferences program.library body)
    if !context.waits then
      let effect := effects 1024 body.statements
      require (!effect.1 && !effect.2.any (suspends program (program.bodies.size+1) [])) "body may suspend indirectly" body.origin

def WellTyped (program : Program) : Prop := validateProgram program = .ok ()
structure CheckedProgram where
  program : Program
  wellTyped : WellTyped program

def checkProgram (program : Program) : Result CheckedProgram :=
  match proof : validateProgram program with
  | .ok () => .ok ⟨program, proof⟩
  | .error errors => .error errors

end LeanVHDL.ResolvedCore.Semantic.Behavior

namespace LeanVHDL.ResolvedCore.Semantic.Behavior

def validateConcurrentStatement (library : Library) (scope : ScopeId) (statement : Statement) : Result Unit :=
  validateStatements library 1024 {scope} [statement]

end LeanVHDL.ResolvedCore.Semantic.Behavior
