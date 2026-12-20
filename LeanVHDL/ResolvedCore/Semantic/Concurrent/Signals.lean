/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Evaluate

/-!
# Selecting and connecting signal elements

The signal helpers map whole objects, indexed names, slices and record fields to scalar
leaves in an elaborated design. These selections let the elaborator check port compatibility
and assemble values from individual associations.

Leaf paths use ordinal positions. Arrays with opposite index directions can therefore
connect corresponding positions while retaining their declared bounds.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

private def invalid (message : String) : Result α := errorAt {} .invalidBinding message

private def paths : Nat → Nat → SubtypeInstance → Result (List (List Nat))
  | 0, _, _ => invalid "composite exceeds elaboration depth"
  | fuel+1, limit, subtype => do
    if !subtype.indices.isEmpty then
      let mut positions : List (List Nat) := [[]]
      for bounds in subtype.indices do
        let some length := bounds.length | invalid "array has non-discrete bounds"
        if length * positions.length > limit then invalid "array exceeds scalar-leaf resource bound"
        positions := positions.flatMap (fun path => (List.range length).map (fun n => path ++ [n]))
      let some element := subtype.components.head? | invalid "array has no element subtype"
      let suffixes ← paths fuel limit element
      if positions.length*suffixes.length > limit then invalid "array exceeds scalar-leaf resource bound"
      return positions.flatMap (fun position => suffixes.map (position ++ ·))
    else if !subtype.components.isEmpty then
      let mut result := []
      for (child,position) in subtype.components.zipIdx do
        result := result ++ (← paths fuel limit child).map (position :: ·)
        if result.length > limit then invalid "record exceeds scalar-leaf resource bound"
      return result
    else return [[]]

def objectLeaves (design : Design) (id : ObjectId) : Result (List SignalLeaf) := do
  let some object := design.objects[id.index]? | invalid "signal object reference is invalid"
  return (← paths design.limits.maxDepth design.limits.maxLeaves object.subtype).map (fun path => {object := id,path})

structure Selected where
  subtype : SubtypeInstance
  leaves : List SignalLeaf
  deriving Repr, Inhabited

private def indexOffset (bounds : Bounds) (value : Value) : Result Nat := do
  let some first := rank? bounds.left | invalid "array index subtype is not discrete"
  let some index := rank? value | invalid "array index is not discrete"
  let some length := bounds.length | invalid "array bounds are not discrete"
  let offset := if bounds.direction == .to then index-first else first-index
  if offset < 0 || offset ≥ length then invalid "array index is outside elaborated bounds"
  return offset.toNat

private def select : Nat → Design → InstanceId → List (DeclId × BoundExpr) → Bool → Expr → Result Selected
  | 0, _, _, _, _, expression => errorAt expression.origin .invalidBinding "signal selection exceeds resource bound"
  | fuel+1, design, owner, aliases, strict, expression => do
    let library := design.program.behavior.library
    match expression.term with
    | .reference id =>
      if let some (_,actual) := aliases.find? (fun (formal,_) => formal == id) then
        return ← select fuel design actual.owner [] strict actual.expression
      let some oid := findObject design owner id | errorAt expression.origin .invalidBinding "signal name has no elaborated object"
      let object := design.objects[oid.index]!
      if object.class_ != .signal then errorAt expression.origin .invalidPortMap "association or driver requires a signal name"
      return {subtype := object.subtype, leaves := ← objectLeaves design oid}
    | .checkSubtype _ value => select fuel design owner aliases strict value
    | .field record field =>
      let base ← select fuel design owner aliases strict record
      if !strict && base.subtype.type.template != record.type then return base
      let .record fields := (library.types[record.type.index]!).shape | invalid "field prefix is not a record"
      let some (_,position) := fields.zipIdx.find? (fun ((id,_),_) => id == field) | invalid "field not found"
      let some child := base.subtype.components[position]? | invalid "record subtype is incomplete"
      let mut offset := 0
      for prior in base.subtype.components.take position do offset := offset + (← paths fuel design.limits.maxLeaves prior).length
      let size := (← paths fuel design.limits.maxLeaves child).length
      return {subtype := child, leaves := (base.leaves.drop offset).take size}
    | .index array indices =>
      let base ← select fuel design owner aliases strict array
      if !strict && base.subtype.type.template != array.type then return base
      if indices.length != base.subtype.indices.length then invalid "index dimension mismatch"
      let mut offset := 0
      for (index,bounds) in indices.zip base.subtype.indices do
        let result := evaluate design owner index
        let value ← match result with
          | .ok value => pure value
          | .error errors => if strict then throw errors else return base
        let some length := bounds.length | invalid "array has invalid bounds"
        offset := offset*length + (← indexOffset bounds value)
      let some child := base.subtype.components.head? | invalid "array has no element subtype"
      let size := (← paths fuel design.limits.maxLeaves child).length
      return {subtype := child, leaves := (base.leaves.drop (offset*size)).take size}
    | .slice array range =>
      let base ← select fuel design owner aliases strict array
      if !strict && base.subtype.type.template != array.type then return base
      let [source] := base.subtype.indices | invalid "slice requires a one-dimensional array"
      let result := evaluateBounds design owner range
      let bounds ← match result with | .ok value => pure value | .error errors => if strict then throw errors else return base
      let some length := bounds.length | invalid "slice bounds are not discrete"
      if length > design.limits.maxLeaves then invalid "slice exceeds scalar-leaf resource bound"
      let some first := rank? bounds.left | invalid "slice bounds are not discrete"
      let some child := base.subtype.components.head? | invalid "array has no element subtype"
      let size := (← paths fuel design.limits.maxLeaves child).length
      let mut leaves := []
      for n in [:length] do
        let index := if bounds.direction == .to then first+(n : Int) else first-(n : Int)
        let index := match bounds.left with | .enumeration _ => Value.enumeration index.toNat | _ => .number (Rat.ofInt index)
        let position ← indexOffset source index
        leaves := leaves ++ (base.leaves.drop (position*size)).take size
      return {subtype := {base.subtype with indices := [bounds]}, leaves}
    | _ => errorAt expression.origin .invalidPortMap "port actual or driver target is not a signal name"

def selectSignal (design : Design) (owner : InstanceId) (expression : Expr)
    (aliases : List (DeclId × BoundExpr) := []) (strict : Bool := true) : Result Selected :=
  select design.limits.maxDepth design owner aliases strict expression

/-- Whole-array bounds convert by position; nominal identity still has to match. -/
def compatible : Nat → SubtypeInstance → SubtypeInstance → Bool
  | 0, _, _ => false
  | fuel+1, formal, actual => formal.type == actual.type &&
    formal.indices.length == actual.indices.length &&
    (formal.indices.zip actual.indices).all (fun (a,b) => a.length == b.length) &&
    formal.components.length == actual.components.length &&
    (formal.components.zip actual.components).all (fun (a,b) => compatible fuel a b)

def valueInSubtype (library : Library) : Nat → SubtypeInstance → Value → Bool
  | 0, _, _ => false
  | fuel+1, subtype, value =>
    let scalarFits := match subtype.scalarRange with
      | none => true
      | some range =>
        let number : Value → Option Rat := fun | .number n => some n | .enumeration n => some (Rat.ofInt n) | _ => none
        match number range.left, number range.right, number value with
        | some a, some b, some n => if range.direction == .to then a ≤ n && n ≤ b else b ≤ n && n ≤ a
        | _, _, _ => false
    scalarFits && valueHasType library 1024 subtype.type.template value &&
    match (library.types[subtype.type.template.index]?).map NominalType.shape,value with
    | some (.array _ _), .array values =>
      let lengths := subtype.indices.mapM Bounds.length
      lengths.any (fun lengths => lengths.foldl (· * ·) 1 == values.length) &&
      subtype.components.head?.any (fun child => values.all (valueInSubtype library fuel child))
    | some (.record _), .record values => subtype.components.length == values.length &&
      (subtype.components.zip values).all (fun (child,value) => valueInSubtype library fuel child value)
    | _, _ => true

def canonicalLeaf (design : Design) (leaf : SignalLeaf) : SignalLeaf := Id.run do
  let mut result := leaf
  let mut visited := []
  for _ in [:design.connections.size+1] do
    if visited.contains result then return result
    visited := result :: visited
    let some connection := design.connections.find? (·.formal == result) | return result
    result := connection.actual
  return result

/-- Whether this scalar leaf is beneath a resolution boundary. -/
def resolvedLeaf (design : Design) (leaf : SignalLeaf) : Bool := Id.run do
  let some object := design.objects[leaf.object.index]? | return false
  let mut subtype := object.subtype
  let mut resolved := subtype.resolved
  let mut path := leaf.path
  for _ in [:design.limits.maxDepth] do
    if path.isEmpty then return resolved
    if !subtype.indices.isEmpty then
      path := path.drop subtype.indices.length
      let some child := subtype.components.head? | return resolved
      subtype := child
    else
      let some child := subtype.components[path.head!]? | return resolved
      path := path.tail
      subtype := child
    resolved := resolved || subtype.resolved
  return resolved

end LeanVHDL.ResolvedCore.Semantic.Concurrent

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

/-- Generic constants also have selectable scalar subelements, but no drivers. -/
def selectFormal (design : Design) (owner : InstanceId) (expression : Expr) : Result Selected := do
  let some declaration := denotedObject expression | errorAt expression.origin .invalidPortMap "formal is not an object name"
  let some id := findObject design owner declaration | errorAt expression.origin .invalidPortMap "formal object is not elaborated"
  let temporary := {design with objects := design.objects.modify id.index (fun object => {object with class_ := .signal})}
  selectSignal temporary owner expression

private def flattenValue : Nat → SubtypeInstance → Value → Result (List Value)
  | 0, _, _ => errorAt {} .invalidCore "value exceeds composite depth"
  | fuel+1, subtype, value => do
    if !subtype.indices.isEmpty then
      let .array values := value | errorAt {} .typeMismatch "array value required"
      let some child := subtype.components.head? | errorAt {} .invalidCore "array has no element subtype"
      return (← values.mapM (flattenValue fuel child)).flatten
    else if !subtype.components.isEmpty then
      let .record values := value | errorAt {} .typeMismatch "record value required"
      return (← (subtype.components.zip values).mapM (fun (s,v) => flattenValue fuel s v)).flatten
    else return [value]

private def rebuildValue : Nat → SubtypeInstance → List Value → Result (Value × List Value)
  | 0, _, _ => errorAt {} .invalidCore "value exceeds composite depth"
  | fuel+1, subtype, values => do
    if !subtype.indices.isEmpty then
      let lengths ← subtype.indices.mapM (fun b => match b.length with | some n => .ok n | none => errorAt {} .invalidCore "invalid array bounds")
      let size := lengths.foldl (· * ·) 1
      let some child := subtype.components.head? | errorAt {} .invalidCore "array has no element subtype"
      let mut rest := values
      let mut result := []
      for _ in [:size] do
        let (value,tail) ← rebuildValue fuel child rest
        rest := tail
        result := result ++ [value]
      return (.array result,rest)
    else if !subtype.components.isEmpty then
      let mut rest := values
      let mut result := []
      for child in subtype.components do
        let (value,tail) ← rebuildValue fuel child rest
        rest := tail
        result := result ++ [value]
      return (.record result,rest)
    else
      let value::rest := values | errorAt {} .invalidCore "incomplete scalar value list"
      return (value,rest)

def updateSelection (design : Design) (object : ObjectId) (selected : Selected) (value : Value) : Result (Option Value) := do
  let source := design.objects[object.index]!
  let some initial := source.initial | return none
  let leaves ← objectLeaves {design with objects := design.objects.modify object.index (fun o => {o with class_ := .signal})} object
  let old ← flattenValue 1024 source.subtype initial
  let updated ← flattenValue 1024 selected.subtype value
  if updated.length != selected.leaves.length then errorAt {} .typeMismatch "association value length mismatch"
  let mut values := old.toArray
  for (leaf,value) in selected.leaves.zip updated do
    let some (_,position) := leaves.zipIdx.find? (fun (candidate,_) => candidate == leaf) | errorAt {} .invalidCore "selected leaf is outside the formal"
    values := values.set! position value
  return some (← rebuildValue 1024 source.subtype values.toList).1

end LeanVHDL.ResolvedCore.Semantic.Concurrent

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

def scalarSubtype (design : Design) (leaf : SignalLeaf) : Option SubtypeInstance := Id.run do
  let some object := design.objects[leaf.object.index]? | return none
  let mut current := object.subtype
  let mut path := leaf.path
  for _ in [:design.limits.maxDepth] do
    if path.isEmpty then return some current
    if !current.indices.isEmpty then
      path := path.drop current.indices.length
      let some child := current.components.head? | return none
      current := child
    else
      let some child := current.components[path.head!]? | return none
      path := path.tail
      current := child
  return none

end LeanVHDL.ResolvedCore.Semantic.Concurrent
