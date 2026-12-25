/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Model

/-!
# Values and access objects during elaboration

An initializer can allocate variables, share access values between calls
and release the designated storage before returning its result. A successful declaration
commits its heap for later initializers and for the start of simulation.
Each allocation retains its concrete subtype,
including array bounds, even if the access type is unconstrained.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

/-- Check the value against the nominal type and every concrete subtype
constraint, including the components of arrays and records. -/
def valueInSubtype (library : Library) : Nat → SubtypeInstance → Value → Bool
  | 0, _, _ => false
  | fuel+1, subtype, value =>
    let scalarFits := match subtype.scalarRange with
      | none => true
      | some r => ScalarInterval.contains ⟨r.left, r.right, r.direction⟩ value
    scalarFits && valueHasType library 1024 subtype.type.template value &&
    match (library.types[subtype.type.template.index]?).map NominalType.shape,value with
    | some (.array _ _), .array values =>
      let lengths := subtype.indices.mapM Bounds.length
      lengths.any (fun lengths => lengths.foldl (· * ·) 1 == values.length) &&
      subtype.components.head?.any (fun child => values.all (valueInSubtype library fuel child))
    | some (.record _), .record values => subtype.components.length == values.length &&
      (subtype.components.zip values).all (fun (child,value) => valueInSubtype library fuel child value)
    | _, _ => true

/-- Resolve an access value and distinguish a null pointer from a released
variable. Both errors point to the dereference in the VHDL source. -/
def designatedVariable (heap : EvaluationHeap) (access : Value) (origin : Origin) :
    Result (Nat × DesignatedVariable) := do
  let .pointer address := access | errorAt origin .typeMismatch "dereference of a null access value"
  let some cell := heap[address]?.join
    | errorAt origin .invalidBinding "access to a deallocated object"
  return (address, cell)

/-- Check both the allocator's own subtype and the subtype imposed by
the access declaration. A constrained array cannot change its length. -/
def checkDesignatedValue (library : Library) (depth : Nat) (subtype : SubtypeInstance)
    (value : Value) (origin : Origin) : Result Unit := do
  unless valueInSubtype library depth subtype value do
    errorAt origin .typeMismatch "value violates designated subtype"

end LeanVHDL.ResolvedCore.Semantic.Concurrent
