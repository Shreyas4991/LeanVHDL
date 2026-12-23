/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Unroll

/-!
# Definite assignment of local variables

A local object has one slot per scalar leaf. Missing slots distinguish a
partial assignment from a complete value. Static subscript, slice and
record selections share the same offset calculation for reads and writes.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- Each slot holds an expression if every incoming path assigned that bit. -/
abbrev Locals (n : Nat) := List (DeclId × List (Option (Formula n)))

/-- Formal parameters inherit unconstrained bounds from actual arguments. -/
abbrev Shapes := List (DeclId × Concurrent.SubtypeInstance)

/-- A contiguous interval of scalar leaves within a single local object. -/
structure Region where
  /-- Declaration identity in the current activation. -/
  id : DeclId
  /-- Number of scalar slots in the entire object. -/
  width : Nat
  /-- Offset from the object's first scalar leaf. -/
  start : Nat
  /-- Subtype of the selected part. -/
  subtype : Concurrent.SubtypeInstance
  /-- Width of this selection after state encoding. -/
  size : Nat

/-- Translate a source index to an ordinal measured from the left bound. -/
private def position (bounds : Concurrent.Bounds) (value : Value) (origin : Origin) :
    Result Nat := do
  let some left := rank? bounds.left | fail "invalid array bound" origin
  let some pos := rank? value | fail "invalid local index" origin
  let offset := if bounds.direction == .to then pos - left else left - pos
  if offset < 0 || offset.toNat >= bounds.length.getD 0 then fail "local index out of bounds" origin
  return offset.toNat

/-- Index dimensions in row-major order, then scale by the element width. -/
private def indexed (size : Concurrent.SubtypeInstance → Nat) (d : Concurrent.Design) (owner : InstanceId) (r : Region)
    (indices : List Expr) (origin : Origin) : Result Region := do
  let some element := r.subtype.components.head? | fail "expected an array" origin
  unless indices.length == r.subtype.indices.length do fail "index dimension mismatch" origin
  let mut offset := 0
  for i in indices, bounds in r.subtype.indices do
    if i.staticness == .dynamic then fail "dynamic temporary index" i.origin
    let pos ← position bounds (← Concurrent.evaluate d owner i) i.origin
    offset := offset * bounds.length.getD 0 + pos
  return {r with start := r.start + offset * size element, subtype := element, size := size element}

/-- Retain slice bounds for a subsequent nested selection. -/
private def sliced (size : Concurrent.SubtypeInstance → Nat) (d : Concurrent.Design) (owner : InstanceId) (r : Region)
    (range : DiscreteRange) (origin : Origin) : Result Region := do
  let [source] := r.subtype.indices | fail "expected a one-dimensional array" origin
  let some elem := r.subtype.components.head? | fail "missing array element" origin
  if range.left.staticness == .dynamic || range.right.staticness == .dynamic then
    fail "dynamic temporary slice" origin
  let part ← Concurrent.evaluateBounds d owner range
  unless source.direction == part.direction do fail "slice direction mismatch" origin
  let some count := part.length | fail "invalid slice bounds" origin
  let pos ← if count == 0 then pure 0 else position source part.left origin
  if pos + count > source.length.getD 0 then fail "slice exceeds array bounds" origin
  return {r with
    start := r.start + pos * size elem, size := count * size elem
    subtype := {r.subtype with indices := [part]}}

/-- Resolve a local name by declaration, independent of pending signal writes. -/
def localRegion (encoding : StateEncoding) (d : Concurrent.Design) (owner : InstanceId) (shapes : Shapes) :
    Nat → Expr → Result Region
  | 0, e => fail "temporary selection exceeds nesting limit" e.origin
  | fuel+1, e => do
    let visit := localRegion encoding d owner shapes fuel
    let size := encodedSize d.program.behavior.library encoding 1024
    match e.term with
    | .reference id =>
      let subtype ← match shapes.lookup id with
        | some s => pure s
        | none => Concurrent.inferExpressionSubtype d owner e
      return ⟨id, size subtype, 0, subtype, size subtype⟩
    | .index base indices => indexed size d owner (← visit base) indices e.origin
    | .slice base range => sliced size d owner (← visit base) range e.origin
    | .field base field =>
      let r ← visit base
      let .record fields := d.program.behavior.library.types[base.type.index]!.shape
        | fail "expected a record" base.origin
      let some (_,i) := fields.zipIdx.find? (fun ((id,_),_) => id == field)
        | fail "unknown record field" e.origin
      let some sub := r.subtype.components[i]? | fail "missing field subtype" e.origin
      let offset := ((r.subtype.components.take i).map size).sum
      return {r with start := r.start + offset, subtype := sub, size := size sub}
    | _ => fail "unsupported local selection" e.origin

/-- A read of an unassigned bit would depend on a previous activation. -/
def requireBits (bits : List (Option (Formula n))) (origin : Origin) : Result (List (Formula n)) :=
  bits.mapM fun bit => match bit with
    | some value => pure value
    | none => fail "temporary read before definite assignment" origin

/-- Replace only the named interval. Other leaves retain their current
expressions or remain unassigned until a later statement. -/
def replaceLocal (locals : Locals n) (r : Region) (bits : List (Formula n))
    (origin : Origin) : Result (Locals n) := do
  let old := (locals.lookup r.id).getD (List.replicate r.width none)
  unless bits.length == r.size && old.length == r.width && r.start + r.size ≤ r.width do
    fail "temporary assignment length mismatch" origin
  let next := old.take r.start ++ bits.map some ++ old.drop (r.start + r.size)
  return (r.id,next) :: locals.filter (·.1 != r.id)

end LeanVHDL.CircuitIR.Netlist.Lowering
