/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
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
  let original := declaration.completionOf.getD id
  let some body := program.behavior.bodies.find? (fun body => match body.owner with
    | .subprogram owner => owner == original || (library.names.declarations[owner.index]?).any (·.completionOf == some original)
    | _ => false) | errorAt declaration.origin .unsupported "driver analysis requires an analyzed procedure body"
  return body

private def targets (design : Design) : Nat → InstanceId → List (DeclId × BoundExpr) → List DeclId → Bool → List Behavior.Statement → Result (List SignalLeaf)
  | 0, _, _, _, _, _ => errorAt {} .unsupported "driver analysis exceeds call/statement depth bound"
  | fuel+1, owner, aliases, active, disconnect, statements => do
    let mut result := []
    for statement in statements do
      match statement.node with
      | .assignSignal target _ .unaffected =>
        let guardedTarget := (denotedObject target).any (fun id => design.program.behavior.library.index.declarations.any (fun site => site.declaration == id && (View.hasToken "bus" site.tree || View.hasToken "register" site.tree)))
        if disconnect && guardedTarget then result := result ++ (← selectSignal design owner target aliases false).leaves
      | .assignSignal target _ _ =>
        let selected ← selectSignal design owner target aliases false
        result := result ++ selected.leaves
      | .branch _ yes no => result := result ++ (← targets design fuel owner aliases active disconnect (yes ++ no))
      | .case_ _ alternatives => result := result ++ (← targets design fuel owner aliases active disconnect (alternatives.flatMap (·.statements)))
      | .loop_ _ _ body => result := result ++ (← targets design fuel owner aliases active disconnect body)
      | .call id args =>
        if !active.contains id && !environmentProcedure design.program.behavior.library id then
          let body ← procedureBody design.program id
          let .subprogram bodyId := body.owner | errorAt statement.origin .invalidCore "procedure body owner mismatch"
          let .callable signature ← Behavior.binding design.program.behavior.library bodyId | errorAt statement.origin .invalidCore "procedure has no signature"
          let mut nested := aliases
          for (formal,actual) in signature.parameters.zip args do
            if let some id := formal.declaration then
              -- Resolve alias chains at the caller boundary, retaining its lexical owner.
              let bound := match actual.term with
                | .reference id => (aliases.find? (fun (key,_) => key == id)).map Prod.snd |>.getD {owner,expression := actual}
                | _ => {owner,expression := actual}
              nested := (id,bound) :: nested.filter (fun (key,_) => key != id)
          result := result ++ (← targets design fuel owner nested (id::active) disconnect body.statements)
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
        targets design design.limits.maxDepth process.owner [] [] false body.statements
      | .equivalent statement guard => targets design design.limits.maxDepth process.owner [] [] guard.isSome [statement]
    for leaf in leaves do drivers := drivers.push {process := ⟨position⟩,target := leaf}
  return drivers

private def outputPort (design : Design) (leaf : SignalLeaf) : Bool := Id.run do
  let some object := design.objects[leaf.object.index]? | return false
  let library := design.program.behavior.library
  let some d := library.names.declarations[object.declaration.index]? | return false
  let some (.object source) := library.bindings[object.declaration.index]?.join | return false
  return d.kind == .port && source.mode != .in_

/-- Sources are checked at every port boundary. A resolved output can combine
several internal drivers while remaining a single source of its actual signal;
an unresolved formal must still reject several internal sources. -/
def checkDriverConflicts (design : Design) : Result Unit := do
  let mut sources : List (SignalLeaf × Sum ProcessId SignalLeaf) := []
  let mut initial : List (SignalLeaf × Sum ProcessId SignalLeaf) := design.drivers.toList.map (fun d => (d.target,.inl d.process))
  for connection in design.connections do
    if outputPort design connection.formal then initial := initial ++ [(connection.actual,.inr connection.formal)]
  for (target,sourceId) in initial do
    let mut leaf := target
    let mut sourceId := sourceId
    for _ in [:design.connections.size+1] do
      if !resolvedLeaf design leaf && sources.any (fun (previous,source) => previous == leaf && source != sourceId) then
        errorAt {} .invalidDriver "multiple sources drive an unresolved scalar signal or port"
      if !sources.contains (leaf,sourceId) then sources := (leaf,sourceId) :: sources
      let some connection := design.connections.find? (·.formal == leaf) | break
      if outputPort design leaf then sourceId := .inr leaf
      leaf := connection.actual

end LeanVHDL.ResolvedCore.Semantic.Concurrent
