/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Analyze
import LeanVHDL.ResolvedCore.Semantic.Behavior.Validate

/-!
# Analyzing process and subprogram bodies

The sequential analyzer translates parsed VHDL statements into typed bodies. It resolves
assignment targets and calls, checks expressions in their lexical scopes and associates loop
control statements with their enclosing loops.

`analyzeLibrary` processes an existing typed library. `analyzeConcurrentStatement` lets
concurrent analysis reuse the same statement rules.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Behavior
open VHDLFrontEnd

private abbrev Build := StateT Library (Except Diagnostics)
private def fail (origin : Origin) (code : ErrorCode) (message : String) : Build α :=
  liftM (errorAt origin code message)
private def expr (point : Names.Point) (tree : CST.Tree) (expected : Option SubtypeId := none) : Build Expr := do
  let (value, library) ← Batch.analyzeExpression (← get) point tree expected
  set library
  return value
private def first (type : TypeId) : Build SubtypeId := do
  let some type := (← get).types[type.index]? | fail {} .invalidCore "missing expression type"
  return type.firstSubtype
private def typed (point : Names.Point) (tree : CST.Tree) (type : TypeId) : Build Expr := do
  expr point tree (some (← first type))

private structure Context where
  point : Names.Point
  source : Nat
  owner : Owner
  /-- Innermost enclosing loop first, with its optional statement label. -/
  loops : List (ScopeId × Option DeclId) := []

private def origin (context : Context) (tree : CST.Tree) : Origin := View.origin context.source tree
private def required (context : Context) (kind : CST.Kind) (tree : CST.Tree) : Build CST.Tree :=
  liftM (View.required context.source kind tree)
private def resultSubtype (context : Context) : Build (Option SubtypeId) := do
  match context.owner with
  | .process_ .. => return none
  | .subprogram id =>
    let .callable signature ← binding (← get) id | fail {} .invalidCore "subprogram has no signature"
    return signature.result

private def subregion (context : Context) (tree : CST.Tree) : Build Units.Region := do
  let library ← get
  let some region := library.index.regions.find? (fun region => region.tree == tree &&
      (library.names.scopes[region.scope.index]?).any (·.parent == some context.point.scope))
    | fail (origin context tree) .invalidCore "statement region was not indexed"
  return region

private def staticDelay (context : Context) (tree : CST.Tree) : Build Expr := do
  let value ← typed context.point tree Builtin.time
  if let some (.number n) := staticValue (← get) value then
    if n < 0 then fail value.origin .invalidLiteral "negative statement delay or timeout"
  return value

private def delay (context : Context) (tree : CST.Tree) : Build DelayMode := do
  let some mechanism := View.child? .delayMechanism tree | return .inertial none
  if View.hasToken "transport" mechanism then return .transport
  let rejection ← (View.child? .expression mechanism).mapM (staticDelay context)
  return .inertial rejection

private def waveform (context : Context) (tree : CST.Tree) (target : Expr) : Build Waveform := do
  if View.hasToken "unaffected" tree then return .unaffected
  let mut elements := []
  for element in View.children .waveformElement tree do
    let trees := View.children .expression element
    let some valueTree := trees.head? | fail (origin context element) .invalidCore "missing waveform value"
    let value ← if (valueTree.tokens.map (·.canonical)) == ["null"] then pure none
      else pure (some (← expr context.point valueTree target.subtype))
    let after ← trees[1]?.mapM (staticDelay context)
    elements := elements ++ [Transaction.mk value after]
  return .transactions elements

private def loopTarget (context : Context) (tree : CST.Tree) : Build ScopeId := do
  let requested := (View.directTokens tree).find? (fun token => [.identifier, .extendedIdentifier].contains token.kind)
  for (scope,label) in context.loops do
    if requested.isNone then return scope
    if let some label := label then
      let declaration ← (← get).names.getDeclaration label
      if declaration.name.key == (Names.Designator.ofToken requested.get!).key then return scope
  fail (origin context tree) .unresolvedName "next/exit must refer to an enclosing loop"

private def labelId (context : Context) (tree : CST.Tree) : Build DeclId := do
  let library ← get
  let some site := library.index.declarations.find? (fun site => site.tree == tree &&
    (library.names.declarations[site.declaration.index]?).any (fun d => d.kind == .label && d.scope == context.point.scope))
    | fail (origin context tree) .invalidCore "statement label was not indexed"
  return site.declaration

/-- Retain an omitted mode until the target is bound. -/
private def explicitMode (tree : CST.Tree) : Option PortMode :=
  if View.hasToken "in" tree then some .in_
  else if View.hasToken "out" tree then some .out
  else none

/-- Conditional and selected assignments share the same typed expression
alternatives. A force schedules an override instead of writing a variable. -/
private def expressionAssignment (tree : CST.Tree) (target value : Expr) : StatementNode :=
  if View.hasToken "force" tree then .force target (explicitMode tree) value
  else .assignVariable target value

/-- Resolve targets independently of their leaves. For an aggregate the
first source expression supplies the type. Resolve all alternatives in
that type and validate the destinations before lowering the assignment. -/
private def assignmentTarget (context : Context) (tree : CST.Tree) (variableTarget : Bool) :
    Build Expr := do
  if View.hasToken "force" tree || View.hasToken "release" tree then
    if (View.child? .aggregate tree).isSome then
      fail (origin context tree) .typeMismatch "force and release require a signal name"
    let target ← expr context.point (← required context .name tree)
    discard (forceMode (← get) target (explicitMode tree))
    return target
  let target ← if let some aggregate := View.child? .aggregate tree then do
      let source := if variableTarget then
          (View.children .expression tree)[if tree.kind? == some .selectedAssignment then 1 else 0]?
        else (tree.find .waveformElement).head?.bind (View.child? .expression)
      let some source := source | fail (origin context tree) .typeMismatch "aggregate target needs a typed source"
      let value ← expr context.point source
      let expected ← first value.type
      let (target, library) ← Batch.analyzeTargetAggregate (← get) context.point aggregate expected
      set library
      pure target
    else expr context.point (← required context .name tree)
  checkTarget (← get) (if variableTarget then .variable else .signal) target
  return target

mutual
private partial def statements (context : Context) (tree : CST.Tree) : Build (List Statement) := do
  (View.nodes tree).mapM (statement context)

private partial def statement (context : Context) (tree : CST.Tree) : Build Statement := do
  let location := origin context tree
  if tree.kind? == some .labelledStmt then
    let id ← labelId context tree
    let [child] := View.nodes tree | fail location .invalidCore "labelled statement has multiple bodies"
    let result ← statementWithLabel context child (some id)
    return {result with origin := location, label := some id}
  statementWithLabel context tree none

private partial def statementWithLabel (context : Context) (tree : CST.Tree) (label : Option DeclId) : Build Statement := do
  let location := origin context tree
  if [.loopStmt, .ifStmt, .caseStmt].any (fun kind => tree.kind? == some kind) then
    let last := (View.directTokens tree).reverse.drop 1 |>.head?
    if let some token := last then
      if [.identifier, .extendedIdentifier].contains token.kind then
        let some id := label | fail location .invalidBinding "end label on an unlabelled statement"
        let declaration ← (← get).names.getDeclaration id
        if declaration.name.key != (Names.Designator.ofToken token).key then fail location .invalidBinding "statement end label does not match"
  let expressions := View.children .expression tree
  let node ← match tree.kind? with
  | some .nullStmt => pure StatementNode.null_
  | some .variableAssignment | some .signalAssignment => assignment context tree
  | some .procedureCall =>
    let (call, library) ← Batch.analyzeProcedureCall (← get) context.point tree
    set library
    return {origin := location, label, node := .call call.1 call.2.1, receiver := call.2.2}
  | some .ifStmt =>
    let condition ← Batch.analyzeCondition context.point (← required context .expression tree)
    let yes ← statements context (← required context .sequentialStatements tree)
    let mut no := []
    if let some alternative := View.child? .elseBranch tree then
      no ← statements context (← required context .sequentialStatements alternative)
    for alternative in (View.children .elsifBranch tree).reverse do
      let condition ← Batch.analyzeCondition context.point (← required context .expression alternative)
      let yes ← statements context (← required context .sequentialStatements alternative)
      no := [{origin := origin context alternative, node := .branch condition yes no}]
    pure (.branch condition yes no)
  | some .caseStmt =>
    if View.hasToken "?" tree then fail location .unsupported "matching case analysis requires matching-operator semantics"
    let selector ← expr context.point (← required context .expression tree)
    let mut alternatives := []
    for alternative in View.children .caseAlternative tree do
      let choices ← (View.nodes alternative |>.filter (fun child => child.kind? != some .sequentialStatements)).mapM (choice context selector)
      alternatives := alternatives ++ [Alternative.mk choices (← statements context (← required context .sequentialStatements alternative))]
    pure (.case_ selector alternatives)
  | some .loopStmt =>
    let region ← subregion context tree
    let library ← get
    let scheme ← if View.hasToken "for" tree then do
      let some parameter := (library.names.scopes[region.scope.index]!).declarations.find? (fun id => (library.names.declarations[id.index]?).any (·.kind == .loopParameter))
        | fail location .invalidCore "loop parameter was not indexed"
      let .object object ← binding library parameter | fail location .invalidCore "loop parameter was not typed"
      let .scalar range := (← subtype library object.subtype).constraint | fail location .invalidCore "loop parameter lacks its range"
      pure (LoopScheme.for_ parameter range)
    else if View.hasToken "while" tree then pure (.while_ (← Batch.analyzeCondition context.point (← required context .expression tree)))
    else pure .forever
    let child := {context with point := region.statementsAt.getD (library.names.point region.scope), loops := (region.scope,label) :: context.loops}
    let body ← statements child (← required context .sequentialStatements tree)
    pure (.loop_ region.scope scheme body)
  | some .nextStmt | some .exitStmt =>
    let target ← loopTarget context tree
    let condition ← expressions.head?.mapM (fun tree => Batch.analyzeCondition context.point tree)
    pure (if tree.kind? == some .nextStmt then .next_ target condition else .exit_ target condition)
  | some .returnStmt =>
    if let .process_ .. := context.owner then fail location .typeMismatch "return is only permitted in a subprogram"
    let expected ← resultSubtype context
    let value ← expressions.head?.mapM (fun tree => expr context.point tree expected)
    if expected.isSome != value.isSome then fail location .typeMismatch "return expression does not match subprogram kind"
    pure (.return_ value)
  | some .waitStmt =>
    if (← resultSubtype context).isSome then fail location .typeMismatch "a function cannot suspend"
    if let .process_ _ sensitivity := context.owner then
      if sensitivity != .absent then fail location .typeMismatch "a process with sensitivity cannot contain wait"
    let signals ← (View.children .name tree).mapM (fun tree => expr context.point tree)
    let condition ← if View.hasToken "until" tree then expressions.head?.mapM (fun tree => Batch.analyzeCondition context.point tree) else pure none
    let timeout ← if View.hasToken "for" tree then expressions.getLast?.mapM (staticDelay context) else pure none
    pure (.wait signals condition timeout)
  | some .assertionStmt =>
    let some condition := expressions.head? | fail location .invalidCore "assertion lacks condition"
    let condition ← Batch.analyzeCondition context.point condition
    let message ← if View.hasToken "report" tree then expressions[1]?.mapM (fun tree => typed context.point tree Builtin.string) else pure none
    let severity ← if View.hasToken "severity" tree then expressions.getLast?.mapM (fun tree => typed context.point tree Builtin.severity) else pure none
    pure (.assert_ condition message severity)
  | some .reportStmt =>
    let message ← typed context.point (← required context .expression tree) Builtin.string
    let severity ← if View.hasToken "severity" tree then expressions[1]?.mapM (fun tree => typed context.point tree Builtin.severity) else pure none
    pure (.report message severity)
  | some .selectedAssignment => selectedAssignment context tree
  | _ => fail location .unsupported s!"sequential analysis is not implemented for {repr tree.kind?}"
  return {origin := location, label, node}

private partial def assignment (context : Context) (tree : CST.Tree) : Build StatementNode := do
  let location := origin context tree
  let isVariable := tree.kind? == some .variableAssignment
  let target ← assignmentTarget context tree isVariable
  let expected ← if let some sid := target.subtype then pure sid else first target.type
  if View.hasToken "release" tree then return .release target (explicitMode tree)
  if View.hasToken "guarded" tree then fail location .unsupported "guarded assignments require block/disconnection analysis"
  let mode ← delay context tree
  let mut branches : List (StatementNode × Option Expr) := []
  let mut pending : Option StatementNode := none
  let mut expectingValue := true
  for child in View.nodes tree do
    if child.kind? == some .waveform then
      pending := some (.assignSignal target mode (← waveform context child {target with subtype := some expected}))
      expectingValue := false
    else if child.kind? == some .expression then
      if (isVariable || View.hasToken "force" tree) && expectingValue then
        pending := some (expressionAssignment tree target (← expr context.point child (some expected)))
        expectingValue := false
      else
        let some value := pending | fail location .invalidCore "conditional assignment lacks a value"
        branches := branches ++ [(value, some (← Batch.analyzeCondition context.point child))]
        pending := none
        expectingValue := true
  if let some value := pending then branches := branches ++ [(value, none)]
  if branches.isEmpty then fail location .invalidCore "assignment lacks values"
  let mut rest : List Statement := []
  for (value,condition) in branches.reverse do
    if let some condition := condition then
      rest := [{origin := location, node := .branch condition [{origin := location, node := value}] rest}]
    else rest := [{origin := location, node := value}]
  let [result] := rest | fail location .invalidCore "assignment did not produce a single statement"
  return result.node

private partial def selectedAssignment (context : Context) (tree : CST.Tree) : Build StatementNode := do
  let location := origin context tree
  if View.hasToken "?" tree then fail location .unsupported "matching selected assignments require matching-operator semantics"
  let selector ← expr context.point (← required context .expression tree)
  let isVariable := View.hasToken ":=" tree
  let target ← assignmentTarget context tree isVariable
  let expected ← if let some sid := target.subtype then pure sid else first target.type
  let mode ← delay context tree
  let mut active := false
  let mut choosing := false
  let mut value : Option StatementNode := none
  let mut choices := []
  let mut alternatives := []
  for child in tree.children do
    if let .token token := child then
      if token.text == "<=" || token.text == ":=" then active := true
      else if token.canonical == "when" then choosing := true
      else if token.text == "," || token.text == ";" then
        if active then
          let some node := value | fail location .invalidCore "selected assignment has no value"
          alternatives := alternatives ++ [Alternative.mk choices [{origin := location, node}]]
          value := none
          choices := []
          choosing := false
    else if active && child.kind? != some .delayMechanism then
      if choosing then choices := choices ++ [← choice context selector child]
      else if isVariable || View.hasToken "force" tree then
        value := some (expressionAssignment tree target (← expr context.point child (some expected)))
      else value := some (.assignSignal target mode (← waveform context child {target with subtype := some expected}))
  return .case_ selector alternatives

private partial def choice (context : Context) (selector : Expr) (tree : CST.Tree) : Build Choice := do
  if View.hasToken "others" tree then return .others
  let expected ← if let some sid := selector.subtype then pure sid else first selector.type
  if tree.kind? == some .range then
    let (range, library) ← Batch.analyzeDiscreteRange (← get) context.point tree (some selector.type)
    set library
    return .range range
  return .value (← expr context.point tree (some expected))
end

/-- A specialized body retains the source of its declaration even if the
instance lives in another file or a nested declarative region. -/
private def sourceFor (library : Library) (scope : ScopeId) : Result Nat := do
  if let some owner := library.names.declarations.find? fun d =>
      d.memberScope == some scope && [.function_, .procedure, .subprogramTemplate].contains d.kind then
    return owner.origin.source
  let mut current := some scope
  for _ in [:library.names.scopes.size+1] do
    if let some scope := current then
      if let some unit := library.index.units.find? (·.scope == scope) then return unit.origin.source
      current := (library.names.scopes[scope.index]?).bind (·.parent)
  errorAt {} .invalidCore "body has no owning design unit"

/-- Analyze every process and subprogram statement body. Concurrent templates
remain separately pending; this does not instantiate or execute a design. -/
def analyzeLibrary (library : Library) : Result CheckedProgram := do
  validateLibrary library
  let action : Build (Array Body) := do
    let mut bodies := #[]
    for region in library.index.regions do
      let some tree := View.child? .sequentialStatements region.tree | continue
      if region.tree.kind? == some .loopStmt then continue
      let source ← sourceFor library region.scope
      let owner ← if region.tree.kind? == some .processStmt then do
        let sensitivity ← if let some list := View.child? .sensitivityList region.tree then
          if View.hasToken "all" list then pure Sensitivity.all
          else pure (.explicit (← (View.children .name list).mapM (fun tree => expr (library.names.point region.scope) tree)))
        else pure .absent
        -- `postponed` is a sibling token in the concrete concurrent statement list.
        let postponed := region.tree.tokens.head?.any (·.canonical == "postponed")
        pure (Owner.process_ postponed sensitivity)
      else
        let some declaration := library.names.declarations.toList.zipIdx.find? (fun (d,_) => d.memberScope == some region.scope && [.function_, .procedure, .subprogramTemplate].contains d.kind)
          | errorAt (View.origin source region.tree) .invalidCore "sequential region lacks a subprogram owner"
        pure (.subprogram ⟨declaration.2⟩)
      let context : Context := {point := region.statementsAt.getD (library.names.point region.scope), source, owner}
      let statements ← statements context tree
      bodies := bodies.push {scope := region.scope, owner, statements, origin := View.origin source region.tree}
    return bodies
  let (bodies, library) ← action.run library
  let pendingConcurrent := library.index.regions.toList.filterMap (fun region => if (View.child? .concurrentStatements region.tree).isSome then some region.scope else none)
  checkProgram {library, bodies, pendingConcurrent}

def analyzeFiles (files : List SourceFile) : Result CheckedProgram := do
  analyzeLibrary (← Semantic.analyzeFiles files)

end LeanVHDL.ResolvedCore.Semantic.Behavior

namespace LeanVHDL.ResolvedCore.Semantic.Behavior
open VHDLFrontEnd

/-- Resolve an equivalent process inside the validated concurrent pass. -/
def Batch.analyzeConcurrentStatement (library : Library) (point : Names.Point) (source : Nat)
    (tree : CST.Tree) : Result (Statement × Library) :=
  (statement {point, source, owner := .process_ false .absent} tree).run library

/-- Check the library at both boundaries when resolving one standalone statement. -/
def analyzeConcurrentStatement (library : Library) (point : Names.Point) (source : Nat)
    (tree : CST.Tree) : Result (Statement × Library) := do
  validateLibrary library
  let (result, updated) ← Batch.analyzeConcurrentStatement library point source tree
  validateLibrary updated
  return (result, updated)

end LeanVHDL.ResolvedCore.Semantic.Behavior
