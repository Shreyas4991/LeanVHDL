/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Model

/-!
# Constraints on composite values

An unconstrained array can occur inside another array or a record. Each
object acquires the missing ranges from its initial value or actual parameter.
A constrained destination retains its own labels and direction. In particular,
a null range is a known range and must never be treated as an open one.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

/-- Fill only the missing index ranges. Retain the target type identity,
scalar constraints and resolution functions at every level. -/
partial def SubtypeInstance.fillOpen (target : SubtypeInstance) (indices : List Bounds)
    (components : List SubtypeInstance) : SubtypeInstance := Id.run do
  let indices := if target.indices.isEmpty then indices else target.indices
  if components.isEmpty || target.components.length != components.length then
    return {target with indices}
  let children := (target.components.zip components).map fun (child, source) =>
    child.fillOpen source.indices source.components
  return {target with indices, components := children}

/-- Specialize an already elaborated declaration without recomputing its bounds. -/
def SubtypeInstance.fromActual (target : SubtypeInstance) (actual : SubtypeInstance) :
    SubtypeInstance :=
  target.fillOpen actual.indices actual.components

/-- An open dimension is represented by a missing range. A record has
no indices of its own, so only its fields can require more information. -/
partial def SubtypeInstance.needsBounds (s : SubtypeInstance) (library : Library) : Bool :=
  (s.indices.isEmpty && library.types[s.type.template.index]?.any
    (fun t => t.shape matches .array ..)) || s.components.any (·.needsBounds library)

/-- A logical array result inherits its array operand's index range
(§9.2.2). A scalar reduction has no result bounds. -/
def logicalRangeSource (library : Library) (id : DeclId) (op : String)
    (result : TypeId) (args : List Expr) : Option Nat := do
  guard (library.names.declarations[id.index]!.predefined)
  guard (["and", "or", "xor", "nand", "nor", "xnor", "not"].contains op)
  guard (library.types[result.index]!.shape matches .array ..)
  args.findIdx? (·.type == result)

end LeanVHDL.ResolvedCore.Semantic.Concurrent
