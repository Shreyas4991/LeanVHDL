/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Simulation.Viewport.Access

/-!
# Viewports in a VHDL hierarchy

This pass checks protected objects across process bodies, subprograms and
instances. It runs after semantic analysis, when both actual and formal
objects have identities, and before elaborating the first initializer.
The host only receives the final access decision.
-/

namespace LeanVHDL.Simulation.Viewport

open ResolvedCore ResolvedCore.Semantic ResolvedCore.Semantic.Concurrent

namespace Policy

/-- An input port reads its actual, an output port updates it. From the
outside the operation on the formal is in the opposite direction. -/
private def association (p : Policy) (a : Association) : Bool := Id.run do
  let some (.object obj) := p.lib.bindings[a.formal.index]?.join | return false
  let reverse := match obj.mode with
    | .in_ => PortMode.out
    | .out | .buffer => PortMode.in_
    | .inout | .linkage => PortMode.inout
  if let some conv := a.conversion then
    unless conv.outward.all (fun e => p.expression e) && conv.inward.all (fun e => p.expression e) do
      return false
  return match a.actual with
    | .open_ => true
    | .default_ value => p.expression value
    | .expression value =>
      p.expression value obj.mode && p.expression a.selection reverse (some a.origin)

/-- Component bindings and configurations can introduce a second map. -/
private def maps (p : Policy) (generics ports : Option (List Association)) : Bool :=
  generics.all (·.all p.association) && ports.all (·.all p.association)

/-- Include private component specializations and configured alternatives. -/
private def instanceMaps (p : Policy) (t : InstanceTemplate) : Bool :=
  let check := fun s : SpecializedBinding => p.maps s.generics s.ports
  t.generics.all p.association && t.ports.all p.association &&
    t.specialized.all check && t.configured.all (fun (_, s) => check s)

/-- Generate conditions and block guards run outside the process bodies. -/
private def concurrent (p : Policy) (s : Concurrent.Statement) : Bool :=
  let alternatives := fun arms : List GenerateAlternative => arms.all fun arm =>
    arm.condition.all (fun e => p.expression e) && arm.choices.all p.choice
  match s.node with
  | .process_ _ => true
  | .equivalent stmt _ _ => p.statement stmt
  | .instance t => p.instanceMaps t
  | .block_ _ generics ports guard =>
    generics.all p.association && ports.all p.association && guard.all (fun x => p.expression x.2)
  | .forGenerate _ _ r => p.range r
  | .ifGenerate arms => alternatives arms
  | .caseGenerate selector arms => p.expression selector && alternatives arms

/-- Check each body once, including explicit sensitivity lists. Calls
check the parameter modes independently at each call site. -/
private def body (p : Policy) (b : Behavior.Body) : Bool :=
  b.statements.all p.statement && match b.owner with
    | .process_ _ (.explicit signals) => signals.all (fun e => p.expression e)
    | _ => true

end Policy

/-- Every layer must permit a use. A design without viewport directives
incurs no extra traversal and still has no public trace or debug access. -/
def check (program : Concurrent.Program) (p : Policy) : Bool := Id.run do
  if p.rules.isEmpty then return true
  let binding := fun rule : BindingRule => p.maps rule.generics rule.ports
  return p.declarations && program.behavior.bodies.all p.body &&
    program.regions.all (·.statements.all p.concurrent) &&
    program.bindingRules.all binding && program.configurations.all (·.rules.all binding) &&
    program.disconnections.all fun d =>
      p.expression d.delay && d.targets.all (fun e => p.expression e .out)

/-- Compile a viewport to the external bindings it would forbid. Matching
the final name only narrows the candidates. The hierarchy builder compares
both declaration IDs when it binds a proxy in a particular instance. This
also covers aliases used in initializers before the hierarchy is complete. -/
def deniedBindings (program : Concurrent.Program) (p : Policy) : List (DeclId × DeclId) := Id.run do
  let mut denied := []
  for ext in p.lib.externals do
    for (target, rule) in p.rules do
      if rule.access == "RW" then continue
      if p.lib.names.declarations[target.index]!.name.key != ext.name.key then continue
      let candidate := {p with rules := [(ext.proxy, rule)]}
      if !check program candidate then denied := (ext.proxy, target) :: denied
  return denied

end LeanVHDL.Simulation.Viewport
