/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Optimize

/-!
# Sharing combinational gates inside a module

Each retained module can reuse results of earlier gates in dependency order.
A copy records its source wire, so subsequent consumers can simplify even
before dead wires are removed. A retained port still drives its original
net. Protected equations never enter either table.
-/

namespace LeanVHDL.CircuitIR.Netlist

namespace Formula

/-- Replace a read once, including reads inside word operands. The caller
supplies the final replacement, so rewriting cannot chase an alias cycle. -/
def rewriteReads (lookup : Fin n → PortInfo → Formula n) : Formula n → Formula n
  | .read i info => lookup i info
  | .constant b => .constant b
  | .not x => .not (x.rewriteReads lookup)
  | .binary op x y => .binary op (x.rewriteReads lookup) (y.rewriteReads lookup)
  | .choose c x y => .choose (c.rewriteReads lookup) (x.rewriteReads lookup) (y.rewriteReads lookup)
  | .word spec i m args => .word spec i m fun j => (args j).rewriteReads lookup

/-- The caller only needs to justify the replacement of individual reads.
The result holds for unknown pin values and undefined arithmetic too. -/
theorem sample_rewriteReads (pins : Array Bit) (lookup : Fin n → PortInfo → Formula n)
    (agree : ∀ i info, sample pins (lookup i info) = pins[i.val]?.join) (x : Formula n) :
    sample pins (x.rewriteReads lookup) = sample pins x := by
  induction x with
  | read i info => exact agree i info
  | constant => rfl
  | not x ih => simp only [rewriteReads, sample, ih]
  | binary op x y hx hy => simp only [rewriteReads, sample, hx, hy]
  | choose c x y hc hx hy => simp only [rewriteReads, sample, hc, hx, hy]
  | word spec i m args ih => simp only [rewriteReads, sample, ih]

end Formula

namespace Optimization

/-- Keys use checked wire identities. Only binary gates permit exchanging
operands, as established by `Formula.sample_binary_comm`. -/
private inductive Key where
  | inverter (input : Nat)
  | binary (op : Binary) (lo hi : Nat)
  | mux (select yes no : Nat)
  deriving BEq, Hashable

/-- Match a single gate. Word operations and nested expressions still
benefit from the emitter's local expression cache. -/
private def key? : Formula n → Option Key
  | .not (.read a _) => some (.inverter a.val)
  | .binary op (.read a _) (.read b _) =>
    some (.binary op (min a.val b.val) (max a.val b.val))
  | .choose (.read c _) (.read a _) (.read b _) => some (.mux c.val a.val b.val)
  | _ => none

/-- Earlier results, indexed by retained instance and by local operation
or target. Siblings may have the same inputs but cannot read each other's wires. -/
structure Sharing (n : Nat) where
  /-- First available driver of each operation in this module. -/
  private drivers : Std.HashMap (Nat × Key) (Binding n) := {}
  /-- Final source of a copy or a duplicate gate. -/
  private aliases : Std.HashMap (Nat × Nat) (Binding n) := {}
  /-- Duplicate gates replaced by reads before liveness analysis. -/
  shared : Nat := 0

/-- A constant may cross a port. A replacement wire must be in scope. -/
def Sharing.reduce (s : Sharing n) (scope : Nat) (known : Std.HashMap Nat Bool)
    (x : Formula n) : Formula n :=
  let lookup := fun (i : Fin n) (info : PortInfo) =>
    match known[i.val]? with
    | some b => Formula.constant b
    | none => match s.aliases[(scope,i.val)]? with
      | some src => .read src.net src.info
      | none => .read i info
  (x.rewriteReads lookup).simplify

/-- Remember a copy or reuse an earlier gate. The original target still
gets a driver in case it is a port or has consumers outside this scope. -/
def Sharing.record (s : Sharing n) (scope : Nat) (g : Gate n) (x : Formula n) :
    Formula n × Sharing n := Id.run do
  let target := (scope,g.target.val)
  if let .read i info := x then
    return (x, {s with aliases := s.aliases.insert target ⟨i,info⟩})
  let some key := key? x | return (x,s)
  if let some src := s.drivers[(scope,key)]? then
    return (.read src.net src.info,
      {s with aliases := s.aliases.insert target src, shared := s.shared + 1})
  return (x, {s with drivers := s.drivers.insert (scope,key) ⟨g.target,g.output⟩})

end Optimization
end LeanVHDL.CircuitIR.Netlist
