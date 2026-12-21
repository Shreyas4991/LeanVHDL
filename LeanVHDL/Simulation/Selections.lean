/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Basic

/-!
# Record and array selections in sequential code

A selection identifies a record field, an array element or a slice.
Fields use declaration order, independent of the order of expressions
in a named aggregate. Multidimensional arrays use one flat list with the last index
varying fastest. An array of arrays instead stores an array value at
each position. A chain of selections can descend through these values.

A procedure captures its target positions at entry. On return it updates
the current value at those positions so other writes survive suspension.
-/

namespace LeanVHDL.Simulation.Compiler

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Locate an element in the left-to-right storage order of a one-dimensional array. -/
def offset (bounds : Concurrent.Bounds) (index : Value) (origin : Origin) : Result Nat := do
  let some first := rank? bounds.left | errorAt origin .invalidCore "non-discrete array bounds"
  let some n := rank? index | errorAt origin .typeMismatch "non-discrete index"
  let distance := if bounds.direction == .to then n - first else first - n
  unless distance ≥ 0 && distance.toNat < bounds.length.getD 0 do
    errorAt origin .typeMismatch "array index outside its bounds"
  return distance.toNat

/-- One step from an enclosing composite to a selected subelement or slice. -/
inductive SelectionStep where
  /-- Index in the record's declared field list. -/
  | field (position : Nat)
  /-- An element can itself be another array. -/
  | element (position : Nat)
  /-- A null slice has length zero and selects no elements. -/
  | slice (start length : Nat)

/-- Resolve a field by declaration identity once during compilation.
The spelling may be shared by unrelated record types or local variables. -/
def SelectionStep.recordField (library : Library) (type : TypeId) (id : DeclId)
    (origin : Origin) : Result SelectionStep := do
  let some (.record fields) := library.types[type.index]?.map NominalType.shape
    | errorAt origin .invalidCore "field selection requires a record"
  let some position := fields.findIdx? (fun field => field.1 == id)
    | errorAt origin .invalidCore "field is absent from the record type"
  return .field position

/-- Convert a list of index values to one position. Check each dimension
before extending the offset so an out-of-range column cannot alias the
next row. -/
def SelectionStep.index (bounds : List Concurrent.Bounds) (indices : List (Value × Origin))
    (origin : Origin) : Result SelectionStep := do
  unless !bounds.isEmpty && bounds.length == indices.length do
    errorAt origin .unsupported "array indexing requires bounds for each dimension"
  let mut position := 0
  for range in bounds, (value, site) in indices do
    let some length := range.length | errorAt site .invalidCore "non-discrete array bounds"
    position := position * length + (← offset range value site)
  return .element position

/-- Check the direction even for null slices. Only a nonempty slice
requires its endpoints to belong to the prefix range (LRM §8.5). -/
def SelectionStep.span (source bounds : Concurrent.Bounds) (origin : Origin) : Result SelectionStep := do
  unless bounds.direction == source.direction do
    errorAt origin .typeMismatch "slice direction differs from the array direction"
  let some length := bounds.length | errorAt origin .invalidCore "non-discrete slice bounds"
  if length == 0 then return .slice 0 0
  let first ← offset source bounds.left origin
  discard (offset source bounds.right origin)
  return .slice first length

/-- Extract a subvalue. A missing field indicates a malformed runtime
value, since the compiler checked the field against the record type. -/
def SelectionStep.select (step : SelectionStep) (value : Value) (origin : Origin) : Result Value := do
  match step, value with
  | .field i, .record fields =>
    let some item := fields[i]? | errorAt origin .invalidCore "record value is missing a field"
    return item
  | .element i, .array items =>
    let some item := items[i]? | errorAt origin .typeMismatch "array index outside its bounds"
    return item
  | .slice start length, .array items =>
    let slice := (items.drop start).take length
    unless slice.length == length do errorAt origin .typeMismatch "slice outside array value"
    return .array slice
  | _, _ => errorAt origin .invalidCore "selection does not match the composite value"

/-- Rebuild the enclosing values from the innermost update outward.
For a slice, pair source and destination by position regardless of the
source's index origin or direction. -/
def SelectionStep.update (origin : Origin) (replacement : Value) :
    List SelectionStep → Value → Result Value
  | [], _ => pure replacement
  | step :: rest, current => do
    let changed ← update origin replacement rest (← step.select current origin)
    match step, current with
    | .field i, .record fields => return .record (fields.set i changed)
    | .element i, .array items => return .array (items.set i changed)
    | .slice start length, .array items =>
      let .array elements := changed | errorAt origin .typeMismatch "expected an array for a slice"
      unless elements.length == length do errorAt origin .typeMismatch "slice length mismatch"
      return .array (items.take start ++ elements ++ items.drop (start + length))
    | _, _ => errorAt origin .invalidCore "selection does not match the composite target"

end LeanVHDL.Simulation.Compiler
