/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Optimize
import LeanVHDL.CircuitIR.Netlist.Preserve
import LeanVHDL.CircuitIR.Netlist.Links

/-!
# Constant propagation and dead logic removal

A forward walk through the original dependency schedule specializes logic
using only constant seeds and earlier constant drivers. A reverse walk
retains everything observed by a port, storage element or preservation
constraint. Scheduling precedes partitioning, so constants can cross
entity boundaries without renumbering a single net.
-/

namespace LeanVHDL.CircuitIR.Netlist

namespace Formula

/-- Replace known inputs without changing wire identities on other reads. -/
def substitute (known : Std.HashMap Nat Bool) : Formula n → Formula n
  | .read i info => match known[i.val]? with
    | some b => .constant b
    | none => .read i info
  | .constant b => .constant b
  | .not x => .not (x.substitute known)
  | .binary op x y => .binary op (x.substitute known) (y.substitute known)
  | .choose c x y => .choose (c.substitute known) (x.substitute known) (y.substitute known)
  | .word spec i m args => .word spec i m (fun j => (args j).substitute known)

/-- Substitute constants and simplify the newly exposed operations. -/
def specialize (known : Std.HashMap Nat Bool) (x : Formula n) : Formula n :=
  (x.substitute known).simplify

/-- Substitution preserves sampling on every pin assignment satisfying
the constant facts, including assignments with unknown remaining pins. -/
theorem sample_substitute (pins : Array Bit) (known : Std.HashMap Nat Bool)
    (agree : ∀ (i : Nat) (b : Bool), known[i]? = some b → pins[i]?.join = some b) (x : Formula n) :
    sample pins (x.substitute known) = sample pins x := by
  induction x with
  | read i info =>
    simp only [substitute, sample]
    split
    · rename_i b h
      exact (agree i.val b h).symm
    · rfl
  | constant => rfl
  | not x ih => simp only [substitute, sample, ih]
  | binary op x y hx hy => simp only [substitute, sample, hx, hy]
  | choose c x y hc hx hy => simp only [substitute, sample, hc, hx, hy]
  | word spec i m args ih => simp only [substitute, sample, ih]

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
  /-- Storage bits, including latches and every memory lane. -/
  storage : Nat
  deriving Repr, BEq

namespace Optimization

open Hierarchy

/-- Facts and specialized equations accumulated in topological order. -/
private structure Forward (n : Nat) where
  /-- Constant values of non-protected wires. -/
  known : Std.HashMap Nat Bool := {}
  /-- Updated equations by original driver target. -/
  equations : Std.HashMap Nat (Formula n) := {}
  /-- Count of newly constant equations. -/
  folded : Nat := 0

/-- Never propagate a power-up value, register output or protected driver. -/
private def forward (p : Program) (keep : Std.HashSet Nat) : Forward p.nets.size := Id.run do
  let mut result : Forward p.nets.size := {}
  for (i,b) in p.seeds do
    unless keep.contains i.val do result := {result with known := result.known.insert i.val b}
  for g in p.gates do
    let i := g.target.val
    if keep.contains i then continue
    let x := g.expression.specialize result.known
    result := {result with equations := result.equations.insert i x}
    if let .constant b := x then
      let extra := if g.expression matches .constant _ then 0 else 1
      result := {result with known := result.known.insert i b, folded := result.folded + extra}
  return result

/-- Specialize data and enable separately. The storage kind, initializer,
clock edge and reset policy are immutable. -/
private def updateCell (s : Forward n) (keep : Std.HashSet Nat) (c : Cell n) : Cell n :=
  if keep.contains c.gate.target.val then c else
  {c with gate := {c.gate with expression := c.gate.expression.specialize s.known}
          enable := c.enable.specialize s.known}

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
  let s := forward p keep
  let updated := parts.map fun part => {part with cells := part.cells.map (updateCell s keep)}
  let live := reachable s p.gates (roots updated keep)
  let result := updated.map (prune s live)
  let stats := {
    original := p.gates.length, retained := (result.map (·.gates.length)).sum
    protectedGates := (p.gates.filter fun g => keep.contains g.target.val).length
    folded := s.folded, storage := m.cells.length }
  (result, stats)

end Optimization
end LeanVHDL.CircuitIR.Netlist
