/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Signals
import LeanVHDL.ResolvedCore.Semantic.Behavior.Analyze

/-!
# Disconnection specifications for guarded signals

Analysis binds the signal names and checks the declared type mark in the
scope of each specification. Elaboration evaluates the delay in each
instance and expands composite targets to scalar leaves. The simulator
can then look up the applicable delay without resolving any source names.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

open VHDLFrontEnd

/-- A disconnection name is locally static, even when the bounds of the
declared signal will only be known during elaboration. A slice retains the
type mark of its prefix. -/
private def disconnectMark (library : Library) : Nat → Expr → Result SubtypeId
  | 0, target => errorAt target.origin .invalidBinding "disconnection name exceeds depth limit"
  | fuel+1, target => do
    match target.term with
    | .slice parent range =>
      unless range.left.staticness == .local && range.right.staticness == .local do
        errorAt target.origin .invalidBinding "disconnection slice must be locally static"
      return ← disconnectMark library fuel parent
    | .index parent indices =>
      unless indices.all (·.staticness == .local) do
        errorAt target.origin .invalidBinding "disconnection index must be locally static"
      discard (disconnectMark library fuel parent)
    | .field parent _ => discard (disconnectMark library fuel parent)
    | .reference _ => pure ()
    | _ => errorAt target.origin .invalidBinding "expected a locally static guarded signal name"
    let some sid := target.subtype | errorAt target.origin .invalidCore "missing guarded signal subtype"
    return (← Behavior.subtype library sid).mark.getD sid

/-- Resolve the final name following the colon, including a package prefix. -/
private def typeMark (library : Library) (site : Units.SpecificationSite)
    (names : List CST.Tree) : Result SubtypeId := do
  let origin := View.origin site.source site.tree
  let some mark := names.getLast? | errorAt origin .invalidCore "missing disconnection type mark"
  let parts := mark.tokens.filterMap fun token =>
    if token.text == "." then none else some (Names.Designator.ofToken token)
  let [id] ← library.names.resolveSelected site.visibleAt parts
    | errorAt origin .ambiguous "disconnection type mark is not unique"
  let .subtype sid ← Behavior.binding library id
    | errorAt origin .typeMismatch "expected a type mark in disconnection specification"
  return sid

/-- ALL and OTHERS range over local declarations with the same type mark.
The scalar expansion below handles exclusions for OTHERS. -/
private def wildcardTargets (library : Library) (site : Units.SpecificationSite)
    (mark : SubtypeId) : Result (List Expr) := do
  let mut targets := []
  for signal in library.names.scopes[site.scope.index]!.declarations do
    let d ← library.names.getDeclaration signal
    unless [.signal, .port].contains d.kind && (library.signalKind signal).guarded do continue
    let .object obj ← Behavior.binding library signal
      | errorAt d.origin .invalidCore "missing guarded signal"
    let sub ← Behavior.subtype library obj.subtype
    if sub.mark.getD obj.subtype != mark then continue
    if d.ordinal >= site.visibleAt.before then
      errorAt d.origin .invalidBinding "guarded signal declared after wildcard disconnection"
    let target : Expr := {
      type := sub.base, subtype := some obj.subtype, term := .reference signal, origin := d.origin }
    targets := target :: targets
  return targets.reverse

/-- Bind one explicit target at the visibility point of its specification. -/
private def explicitTarget (site : Units.SpecificationSite) (mark : SubtypeId)
    (name : CST.Tree) : StateT Library Result Expr := do
  let (target, library) ← analyzeExpression (← get) site.visibleAt name
  set library
  let some signal := denotedObject target | errorAt target.origin .typeMismatch "expected a signal name"
  let d ← library.names.getDeclaration signal
  unless [.signal, .port].contains d.kind && d.scope == site.scope && (library.signalKind signal).guarded do
    errorAt target.origin .invalidBinding "disconnect requires a guarded signal declared in this part"
  unless (← disconnectMark library 1024 target) == mark do
    errorAt target.origin .typeMismatch "disconnection type mark differs from the declared mark"
  return target

/-- Check statically known delays now. A generic-dependent value is checked
again when its actual value becomes available in the elaborated hierarchy. -/
private def delayExpression (site : Units.SpecificationSite) : StateT Library Result Expr := do
  let time ← View.required site.source .expression site.tree
  let expected := (← get).types[Builtin.time.index]!.firstSubtype
  let (delay, library) ← analyzeExpression (← get) site.visibleAt time (some expected)
  set library
  if delay.staticness == .dynamic then errorAt delay.origin .typeMismatch "disconnection time must be static"
  if let some (.number n) := staticValue library delay then
    if n < 0 then errorAt delay.origin .invalidLiteral "negative disconnection time"
  return delay

/-- Bind all specifications in declaration order. A wildcard closes only
its own scope and type mark for further specifications (§7.4). -/
def analyzeDisconnections (library : Library) : Result (Array Disconnection × Library) := do
  let mut result := #[]
  let mut closed := []
  let mut library := library
  for site in library.index.disconnectionSites do
    let origin := View.origin site.source site.tree
    let scope := site.scope
    let names := View.children .name site.tree
    let mark ← typeMark library site names
    if closed.contains (scope, mark) then
      errorAt origin .invalidBinding "a wildcard must be the last disconnection specification for its type"
    let (delay, updated) ← (delayExpression site).run library
    library := updated
    let others := View.hasToken "others" site.tree
    let targets ← if others || View.hasToken "all" site.tree then do
        closed := (scope, mark) :: closed
        wildcardTargets library site mark
      else do
        let (targets, updated) ← (names.dropLast.mapM (explicitTarget site mark)).run library
        library := updated
        pure targets
    result := result.push {scope, targets, delay, others}
  return (result, library)

/-- Evaluate static disconnection times after generic binding. Distinct
instances of one declaration have distinct object IDs. Expand each name
into scalar positions to detect overlaps, including through slices. -/
def disconnectionDelays (design : Design) : Result (Std.HashMap (Nat × List Nat) Nat) := do
  let mut delays := {}
  if design.program.disconnections.isEmpty then return delays
  for inst in design.instances, i in [:design.instances.size] do
    let owner : InstanceId := ⟨i⟩
    for spec in design.program.disconnections do
      unless inst.scopes.contains spec.scope || (inst.packages.lookup spec.scope).isSome ||
          (inst.libraryPackages.lookup spec.scope).isSome do continue
      let .number time ← evaluate design owner spec.delay
        | errorAt spec.delay.origin .typeMismatch "expected a disconnection time"
      if time < 0 || time.den != 1 then
        errorAt spec.delay.origin .invalidLiteral "disconnection requires nonnegative whole femtoseconds"
      for target in spec.targets do
        let selected ← selectSignal design owner target
        for leaf in selected.leaves do
          let key := (leaf.object.index, leaf.path)
          if delays.contains key then
            if spec.others then continue
            errorAt target.origin .invalidBinding "multiple disconnection specifications for a signal"
          delays := delays.insert key time.num.toNat
  return delays

end LeanVHDL.ResolvedCore.Semantic.Concurrent
