/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Simulation.Bindings

/-!
# Compiling conversions at port boundaries

A conversion consumes one selected value, even if it spans many scalar
signals. The network samples the value in propagation order. The ordinary
expression compiler evaluates the conversion in the enclosing instance,
where it can access the same files and protected objects as a process.
-/

namespace LeanVHDL.Simulation.Compiler

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Pass the sampled value through a temporary local binding. Reading the
original expression here would fetch an effective signal value from the
previous cycle instead of the driving value being propagated. -/
private def transfer (compile : CompileOperand) (kernel : Kernel)
    (connection : Concurrent.ConvertedConnection) (source target : Concurrent.Selected)
    (expr : Expr) : Compile PortTransfer := do
  let path := kernel.design.instances[connection.caller.index]!.path
  if (denotedObject expr).isSome then
    return {source, target, path, origin := expr.origin, apply := fun _ value => pure value}
  let key := kernel.design.objects[connection.formal.index]!.declaration
  let ctx : Context := {
    kernel, pid := ⟨0⟩, owner := connection.caller, objects := [(key, source.subtype)]}
  let localArg (arg : Expr) : Expr := {arg with term := .reference key}
  let term ← match expr.term with
    | .call callee [arg] => pure (Term.call callee [localArg arg])
    | .convert type arg => pure (.convert type (localArg arg))
    | _ => errorAt expr.origin .invalidCore "expected a unary port conversion"
  let read ← contents compile ctx {expr with term}
  return {
    source, target, origin := expr.origin
    path
    apply := fun snapshot value => read snapshot [(key, Operand.ofSubtype value source.subtype)]}

/-- The outward pass visits a resolved composite at its last leaf, even
when a conversion supplies an earlier field. Schedule the conversion there
so the resolver sees the entire source. -/
private def groupEnds (routes : Array Route) : Array Nat := Id.run do
  let mut ends := Array.range routes.size
  for route in routes, i in [:routes.size] do
    if let some (_, width) := route.group then
      for j in [i+1-width:i+1] do ends := ends.set! j i
  return ends

/-- The resolver expects one complete composite per source. A child may
drive some fields directly and others through conversions. Prepare one
consistent order across fields before entering the simulation loop. -/
private def orderSources (kernel : Kernel) (routes : Array Route) : Array Route := Id.run do
  if !routes.any (·.group.isSome) then return routes
  let mut owners := Array.replicate routes.size 0
  for c in kernel.design.connections do
    let owner := kernel.design.objects[c.formal.object.index]!.owner.index
    owners := owners.set! (kernel.slot c.formal) owner
  let mut converted : Array (List Nat) := Array.replicate routes.size []
  for c in kernel.design.converted do
    if c.conversion.outward.isNone then continue
    let owner := kernel.design.objects[c.formal.index]!.owner.index
    for leaf in c.selection.leaves do
      converted := converted.modify (kernel.slot leaf) (owner :: ·)
  let mut result := routes
  for ids in converted, i in [:routes.size] do
    if ids.isEmpty then continue
    -- Outward transfers and their results are each prepended once.
    -- Direct mappings already visit child instances in descending order.
    let all := (routes[i]!.outputs.map (owners[·]!)) ++ ids.reverse
    let sorted := all.zipIdx.mergeSort fun a b => a.1 ≥ b.1
    let order := sorted.map Prod.snd
    if order != List.range order.length then
      result := result.modify i fun r => {r with portOrder := order}
  return result

/-- Bind each conversion once at the receiving end. A null source may
still produce a nonempty result. A null destination has no slots to drive. -/
def compileTransfers (compile : CompileOperand) (kernel : Kernel) : Compile Kernel := do
  if kernel.design.converted.isEmpty then return kernel
  let ends := groupEnds kernel.routes
  let mut routes := kernel.routes
  let mut transfers := #[]
  for c in kernel.design.converted do
    if let (some outward, some last) := (c.conversion.outward, c.selection.leaves.getLast?) then
      let i := transfers.size
      transfers := transfers.push (← transfer compile kernel c c.formalView c.selection outward)
      routes := routes.modify ends[kernel.slot last]! fun r => {r with outward := i :: r.outward}
    if let some inward := c.conversion.inward then
      if let some first := c.formalView.leaves.head? then
        let i := transfers.size
        transfers := transfers.push (← transfer compile kernel c c.selection c.formalView inward)
        routes := routes.modify (kernel.slot first) fun r => {r with inward := some i}
  return {kernel with routes := orderSources kernel routes, transfers}

end LeanVHDL.Simulation.Compiler
