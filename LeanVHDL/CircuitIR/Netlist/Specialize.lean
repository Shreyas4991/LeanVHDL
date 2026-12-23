/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Sharing
import LeanVHDL.CircuitIR.Netlist.Preserve
import LeanVHDL.CircuitIR.Netlist.Links

/-!
# Constant propagation, gate sharing and dead logic removal

A forward walk through the original dependency schedule specializes logic
using constants and earlier results in the same module. A reverse walk
retains everything observed by a port, storage element or preservation
constraint. Scheduling precedes partitioning, so constants can cross
entity boundaries without renumbering a single net.
-/

namespace LeanVHDL.CircuitIR.Netlist

namespace Formula

/-- Replace known inputs without changing wire identities on other reads. -/
def substitute (known : Std.HashMap Nat Bool) (x : Formula n) : Formula n :=
  x.rewriteReads fun i info => match known[i.val]? with
    | some b => .constant b
    | none => .read i info

/-- Substitute constants and simplify the newly exposed operations. -/
def specialize (known : Std.HashMap Nat Bool) (x : Formula n) : Formula n :=
  (x.substitute known).simplify

/-- Substitution preserves sampling on every pin assignment satisfying
the constant facts, including assignments with unknown remaining pins. -/
theorem sample_substitute (pins : Array Bit) (known : Std.HashMap Nat Bool)
    (agree : ∀ (i : Nat) (b : Bool), known[i]? = some b → pins[i]?.join = some b) (x : Formula n) :
    sample pins (x.substitute known) = sample pins x := by
  apply sample_rewriteReads
  intro i info
  split
  · rename_i b h
    exact (agree i.val b h).symm
  · rfl

/-- Every specialized equation has the same value wherever its input
constants hold. No assumption about the values of other inputs is needed. -/
theorem sample_specialize (pins : Array Bit) (known : Std.HashMap Nat Bool)
    (agree : ∀ (i : Nat) (b : Bool), known[i]? = some b → pins[i]?.join = some b) (x : Formula n) :
    sample pins (x.specialize known) = sample pins x := by
  rw [specialize, sample_simplify, sample_substitute pins known agree]

end Formula

/-- Size of the elaborated circuit before and after the global optimizer.
Counts refer to instances, including repeated uses of a shared module. -/
structure OptimizationStats where
  /-- Combinational equations before optimization. -/
  original : Nat
  /-- Combinational equations still driving an observable net. -/
  retained : Nat
  /-- Equations retained without rewriting due to structural constraints. -/
  protectedGates : Nat
  /-- New constant drivers discovered before pruning. -/
  folded : Nat
  /-- Duplicate gates replaced by a read before pruning. -/
  shared : Nat := 0
  /-- Storage bits, including latches and every memory lane. -/
  storage : Nat
  deriving Repr, BEq

namespace Optimization

open Hierarchy

/-- Facts and specialized equations accumulated in topological order. -/
private structure Forward (n : Nat) where
  /-- Constant values of non-protected wires. -/
  known : Std.HashMap Nat Bool := {}
  /-- Reusable wires from already visited gates. -/
  sharing : Sharing n := {}
  /-- Updated equations by original driver target. -/
  equations : Std.HashMap Nat (Formula n) := {}
  /-- Count of newly constant equations. -/
  folded : Nat := 0

/-- Index the partition without losing the global dependency order. A
flattened gate belongs to its nearest surviving enclosing module. -/
private def owners (parts : List (Part n)) : Std.HashMap Nat Nat := Id.run do
  let mut result := {}
  for part in parts do
    for g in part.gates do result := result.insert g.target.val part.id.index
  return result

/-- Never propagate a power-up value, register output or protected driver. -/
private def forward (p : Program) (keep : Std.HashSet Nat)
    (scopeOf : Std.HashMap Nat Nat) : Forward p.nets.size := Id.run do
  let mut result : Forward p.nets.size := {}
  for (i,b) in p.seeds do
    unless keep.contains i.val do result := {result with known := result.known.insert i.val b}
  for g in p.gates do
    let i := g.target.val
    if keep.contains i then continue
    let some scope := scopeOf[i]? | continue
    let x := result.sharing.reduce scope result.known g.expression
    let (x,sharing) := result.sharing.record scope g x
    result := {result with sharing, equations := result.equations.insert i x}
    if let .constant b := x then
      let extra := if g.expression matches .constant _ then 0 else 1
      result := {result with known := result.known.insert i b, folded := result.folded + extra}
  return result

/-- Specialize data and enable separately. The storage kind, initializer,
clock edge and reset policy are immutable. -/
private def updateCell (s : Forward n) (keep : Std.HashSet Nat) (scope : Nat)
    (c : Cell n) : Cell n :=
  if keep.contains c.gate.target.val then c else
  let reduce := s.sharing.reduce scope s.known
  {c with gate := {c.gate with expression := reduce c.gate.expression}
          enable := reduce c.enable}

/-- Every surviving port is observable, even if its parent ignores it.
Clock, reset, enable and data paths all belong to the live set. -/
private def roots (parts : List (Part n)) (keep : Std.HashSet Nat) : Std.HashSet Nat := Id.run do
  let mut live := keep
  for part in parts do
    for port in part.ports do
      for pin in port.pins do live := live.insert pin.val
    for c in part.cells do
      for pin in cellInputs c do live := live.insert pin.val
  return live

/-- One reverse pass suffices because every combinational dependency
precedes its consumer in the checked schedule. -/
private def reachable (s : Forward n) (gates : List (Gate n)) (initial : Std.HashSet Nat) :
    Std.HashSet Nat := Id.run do
  let mut live := initial
  for g in gates.reverse do
    if live.contains g.target.val then
      let x := s.equations.getD g.target.val g.expression
      for i in x.dependencies do live := live.insert i.val
  return live

/-- Keep the source metadata and identities of every surviving driver. -/
private def prune (s : Forward n) (live : Std.HashSet Nat) (part : Part n) : Part n :=
  let gates := part.gates.filterMap fun g =>
    if live.contains g.target.val then
      some {g with expression := s.equations.getD g.target.val g.expression}
    else none
  {part with gates, seeds := part.seeds.filter (fun (i,_) => live.contains i.val)}

/-- Optimize once per design and distribute the resulting equations back
to their original owners. The same pass supports flat and hierarchical RTL. -/
def run (m : Machine) (keep : Std.HashSet Nat) (parts : List (Part m.logic.program.nets.size)) :
    List (Part m.logic.program.nets.size) × OptimizationStats :=
  let p := m.logic.program
  let s := forward p keep (owners parts)
  let updated := parts.map fun part =>
    {part with cells := part.cells.map (updateCell s keep part.id.index)}
  let live := reachable s p.gates (roots updated keep)
  let result := updated.map (prune s live)
  let stats := {
    original := p.gates.length, retained := (result.map (·.gates.length)).sum
    protectedGates := (p.gates.filter fun g => keep.contains g.target.val).length
    folded := s.folded, shared := s.sharing.shared, storage := m.cells.length }
  (result, stats)

end Optimization
end LeanVHDL.CircuitIR.Netlist
