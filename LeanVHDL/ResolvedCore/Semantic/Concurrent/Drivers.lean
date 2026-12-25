/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Signals

/-!
# Signal drivers and source conflicts

Driver discovery identifies the scalar signals each process can drive, including assignments
through procedure parameters. Assignments from different branches of one process share a
driver for each target leaf.

Conflict checking follows sources across port boundaries. A resolved output can combine
several internal drivers while contributing a single source to its actual signal.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

/-- Resolve a procedure declaration or completion to its analyzed body.
Driver discovery and simulation must use the same formal parameter identities. -/
def procedureBody (program : Program) (id : DeclId) : Result Behavior.Body := do
  let library := program.behavior.library
  let declaration ← library.names.getDeclaration id
  let some body := program.behavior.bodyFor? id
    | errorAt declaration.origin .unsupported "driver analysis requires an analyzed procedure body"
  return body

/-- Resolve writable signal actuals and collect the complete driver footprint
of a procedure call before examining assignments in the body. -/
private def procedureTargets (design : Design) (owner : InstanceId) (aliases : List (DeclId × Selected))
    (body : Behavior.Body) (args : List Expr) (origin : Origin) : Result (List (DeclId × Selected) × List SignalLeaf) := do
  let mut result := []
  let .subprogram bodyId := body.owner | errorAt origin .invalidCore "procedure body owner mismatch"
  let .callable signature ← Behavior.binding design.program.behavior.library bodyId | errorAt origin .invalidCore "procedure has no signature"
  let mut nested := aliases
  for (formal,actual) in signature.parameters.zip args do
    if formal.class_ != .signal || formal.mode == .in_ then continue
    if let some key := formal.declaration then
      let actualView ← selectParameter design owner actual aliases
      let view ← actualView.parameter design owner formal.subtype actual.origin
      -- §4.2.2.3 assigns the caller a driver for the entire actual,
      -- even if the body writes only one subelement of the formal.
      result := result ++ view.leaves
      nested := (key, view) :: nested
  return (nested, result)

/-- Follow every branch and reachable impure call. An unaffected waveform
contributes a driver only when its guard can disconnect the target. -/
private def targets (design : Design) : Nat → InstanceId → List (DeclId × Selected) →
    List DeclId → Bool → List Behavior.Statement → List Expr → Result (List SignalLeaf)
  | 0, _, _, _, _, _, _ => errorAt {} .unsupported "driver analysis exceeds call/statement depth bound"
  | fuel+1, owner, aliases, active, disconnect, statements, initial => do
    let mut result := []
    let program := design.program.behavior
    -- Procedures carry signal aliases and are visited at their call sites.
    -- An impure function can capture those aliases or a process signal.
    let refs := Behavior.statementReferences 1 statements ++
      initial.flatMap (Behavior.expressionReferences 1024)
    for id in refs.eraseDups do
      if active.contains id then continue
      let some (.callable signature) := program.library.bindings[id.index]?.join | continue
      if signature.result.isNone || signature.pure_ then continue
      let some body := program.bodyFor? id | continue
      result := result ++ (← targets design fuel owner aliases (id :: active) disconnect body.statements
        (Behavior.initializers program.library body))
    for statement in statements do
      match statement.node with
      | .assignSignal target _ waveform =>
        for name in Behavior.destinations target do
          if waveform == .unaffected then
            unless disconnect && (denotedObject name).any (fun id => (program.library.signalKind id).guarded) do
              continue
          let selected ← selectSignal design owner name (strict := false) (views := aliases)
          result := result ++ selected.leaves
      | .branch _ yes no => result := result ++ (← targets design fuel owner aliases active disconnect (yes ++ no) [])
      | .case_ _ _ alternatives => result := result ++ (← targets design fuel owner aliases active disconnect (alternatives.flatMap (·.statements)) [])
      | .loop_ _ _ body => result := result ++ (← targets design fuel owner aliases active disconnect body [])
      | .call id args =>
        if !active.contains id && !nativeProcedure design.program.behavior.library id then
          let body ← procedureBody design.program id
          let (nested, leaves) ← procedureTargets design owner aliases body args statement.origin
          result := result ++ leaves
          result := result ++ (← targets design fuel owner nested (id::active) disconnect body.statements
            (Behavior.initializers program.library body))
      | _ => pure ()
    return result.eraseDups

/-- One driver per process and scalar target, shared by all assignment branches.
Force/release do not create ordinary waveform drivers. -/
def discoverDrivers (design : Design) : Result (Array Driver) := do
  let mut drivers := #[]
  for (process,position) in design.processes.toList.zipIdx do
    let leaves ← match process.code with
      | .association _ selection _ => pure (← selectSignal design process.owner selection).leaves
      | .body scope =>
        let some body := design.program.behavior.bodies.find? (·.scope == scope) | errorAt {} .invalidCore "process body is absent"
        targets design design.limits.maxDepth process.owner [] [] false body.statements []
      | .equivalent statement guard => targets design design.limits.maxDepth process.owner [] [] guard.isSome [statement] []
    for leaf in leaves do drivers := drivers.push {process := ⟨position⟩,target := leaf}
  return drivers

private def outputPort (design : Design) (leaf : SignalLeaf) : Bool := Id.run do
  let some object := design.objects[leaf.object.index]? | return false
  let library := design.program.behavior.library
  let some d := library.names.declarations[object.declaration.index]? | return false
  let some (.object source) := library.bindings[object.declaration.index]?.join | return false
  return d.kind == .port && ![.in_, .linkage].contains source.mode

/-- A process or child instance contributing to a whole-composite
resolver must contribute exactly once to every scalar subelement
(§6.4.2.3). Independent scalar resolvers impose no such restriction. -/
private def checkCompositeSources (design : Design)
    (sources : List (SignalLeaf × Sum ProcessId SignalLeaf)) : Result Unit := do
  let mut groups : Std.HashMap (Nat × List Nat × Bool × Nat) (List (List Nat) × Nat) := {}
  for (leaf, source) in sources do
    let some (_, subtype, root) := leafResolution design leaf | continue
    if subtype.components.isEmpty then continue
    let owner := match source with
      | .inl process => (false, process.index)
      | .inr formal => (true, design.objects[formal.object.index]!.owner.index)
    let key := (leaf.object.index, root, owner)
    let (paths, size) := groups[key]?.getD ([], leafCount design.limits.maxDepth subtype)
    if paths.contains leaf.path then
      errorAt {} .invalidDriver "duplicate source for a resolved composite subelement"
    groups := groups.insert key (leaf.path :: paths, size)
  for ((object, _), (paths, size)) in groups do
    if paths.length != size then
      let declaration := design.objects[object]!.declaration
      let site ← design.program.behavior.library.names.getDeclaration declaration
      errorAt site.origin .invalidDriver "a composite resolution source must drive every scalar subelement"

/-- Sources are checked at every port boundary. A resolved output can combine
several internal drivers while remaining a single source of its actual signal;
an unresolved formal must still reject several internal sources. -/
def checkDriverConflicts (design : Design) : Result Unit := do
  let mut sources : List (SignalLeaf × Sum ProcessId SignalLeaf) := []
  let mut initial : List (SignalLeaf × Sum ProcessId SignalLeaf) := design.drivers.toList.map (fun d => (d.target,.inl d.process))
  for connection in design.connections do
    if outputPort design connection.formal then initial := initial ++ [(connection.actual,.inr connection.formal)]
  for connection in design.converted do
    if connection.conversion.outward.isNone then continue
    let source := connection.formalView.leaves.headD {object := connection.formal}
    for actual in connection.selection.leaves do
      initial := (actual, .inr source) :: initial
  checkCompositeSources design initial
  for (target,sourceId) in initial do
    let obj := design.objects[target.object.index]!
    if let some (id, condition) := design.instances[obj.owner.index]!.guard then
      if obj.declaration == id then
        errorAt condition.origin .invalidDriver "the implicit GUARD signal cannot have a source"
    let mut leaf := target
    let mut sourceId := sourceId
    for _ in [:design.connections.size+1] do
      if !resolvedLeaf design leaf && sources.any (fun (previous,source) => previous == leaf && source != sourceId) then
        let object := design.objects[leaf.object.index]!
        let site ← design.program.behavior.library.names.getDeclaration object.declaration
        errorAt site.origin .invalidDriver "multiple sources drive an unresolved scalar signal or port"
      if !sources.contains (leaf,sourceId) then sources := (leaf,sourceId) :: sources
      let some connection := design.connections.find? (·.formal == leaf) | break
      if outputPort design leaf then sourceId := .inr leaf
      leaf := connection.actual

end LeanVHDL.ResolvedCore.Semantic.Concurrent
