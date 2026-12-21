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

/-- Count the slots contributed by a subtype, including nested record fields. -/
def leafCount : Nat → SubtypeInstance → Nat
  | 0, _ => 0
  | fuel + 1, subtype =>
    if !subtype.indices.isEmpty then
      let length := subtype.indices.foldl (fun n b => n * b.length.getD 0) 1
      length * (subtype.components.head?.map (leafCount fuel)).getD 0
    else if subtype.components.isEmpty then 1
    else (subtype.components.map (leafCount fuel)).sum

/-- All scalar components in declaration order, identified by complete ordinal paths. -/
def objectLeaves (design : Design) (id : ObjectId) : Result (List SignalLeaf) := do
  let some object := design.objects[id.index]? | invalid "signal object reference is invalid"
  return (← paths design.limits.maxDepth design.limits.maxLeaves object.subtype).map (fun path => {object := id,path})

/-- A view of a signal, retaining the bounds of the selected name. -/
structure Selected where
  /-- Subtype of the view, including the range of a slice. -/
  subtype : SubtypeInstance
  /-- Scalar destinations in the view's left-to-right order. -/
  leaves : List SignalLeaf
  deriving Repr, Inhabited

/-- Project a checked field position onto its contiguous scalar interval. -/
def Selected.field (base : Selected) (position : Nat) : Result Selected := do
  let some child := base.subtype.components[position]? | invalid "record subtype is incomplete"
  let start := ((base.subtype.components.take position).map (leafCount 1024)).sum
  return {subtype := child, leaves := (base.leaves.drop start).take (leafCount 1024 child)}

/-- Select an element or a slice after validating the indices. The stride
is the number of scalar leaves in an element, even for an array of records. -/
def Selected.region (base : Selected) (position : Nat) (slice : Option Bounds := none) :
    Result Selected := do
  let some child := base.subtype.components.head? | invalid "array has no element subtype"
  let width := leafCount 1024 child
  let subtype := match slice with
    | none => child
    | some range => {base.subtype with indices := [range]}
  let size := width * (slice.bind Bounds.length).getD 1
  return {subtype, leaves := (base.leaves.drop (position * width)).take size}

private def indexOffset (bounds : Bounds) (value : Value) : Result Nat := do
  let some first := rank? bounds.left | invalid "array index subtype is not discrete"
  let some index := rank? value | invalid "array index is not discrete"
  let some length := bounds.length | invalid "array bounds are not discrete"
  let offset := if bounds.direction == .to then index-first else first-index
  if offset < 0 || offset ≥ length then invalid "array index is outside elaborated bounds"
  return offset.toNat

private def select (views : List (DeclId × Selected)) : Nat → Design → InstanceId → List (DeclId × BoundExpr) → Bool → Expr → Result Selected
  | 0, _, _, _, _, expression => errorAt expression.origin .invalidBinding "signal selection exceeds resource bound"
  | fuel+1, design, owner, aliases, strict, expression => do
    let library := design.program.behavior.library
    match expression.term with
    | .reference id =>
      if let some view := views.lookup id then return view
      if let some (_,actual) := aliases.find? (fun (formal,_) => formal == id) then
        return ← select views fuel design actual.owner [] strict actual.expression
      let some oid := findObject design owner id | errorAt expression.origin .invalidBinding "signal name has no elaborated object"
      let object := design.objects[oid.index]!
      if object.class_ != .signal then errorAt expression.origin .invalidPortMap "association or driver requires a signal name"
      return {subtype := object.subtype, leaves := ← objectLeaves design oid}
    | .arrayView sid value =>
      let base ← select views fuel design owner aliases strict value
      let subtype ← specialize design owner sid
      unless matchingDimensions subtype.indices base.subtype.indices do
        errorAt expression.origin .typeMismatch "alias length differs from its signal"
      return {base with subtype}
    | .checkSubtype _ value => select views fuel design owner aliases strict value
    | .field record field =>
      let base ← select views fuel design owner aliases strict record
      if !strict && !staticName (fuel + 1) expression then return base
      let .record fields := (library.types[record.type.index]!).shape | invalid "field prefix is not a record"
      let some (_,position) := fields.zipIdx.find? (fun ((id,_),_) => id == field) | invalid "field not found"
      base.field position
    | .index array indices =>
      let base ← select views fuel design owner aliases strict array
      if !strict && !staticName (fuel + 1) expression then return base
      if indices.length != base.subtype.indices.length then invalid "index dimension mismatch"
      let mut offset := 0
      for (index,bounds) in indices.zip base.subtype.indices do
        let result := evaluate design owner index
        let value ← match result with
          | .ok value => pure value
          | .error errors => if strict then throw errors else return base
        let some length := bounds.length | invalid "array has invalid bounds"
        offset := offset*length + (← indexOffset bounds value)
      base.region offset
    | .slice array range =>
      let base ← select views fuel design owner aliases strict array
      if !strict && !staticName (fuel + 1) expression then return base
      let [source] := base.subtype.indices | invalid "slice requires a one-dimensional array"
      let result := evaluateBounds design owner range
      let bounds ← match result with | .ok value => pure value | .error errors => if strict then throw errors else return base
      unless bounds.direction == source.direction do
        errorAt expression.origin .typeMismatch "slice direction differs from the array direction"
      let some length := bounds.length | invalid "slice bounds are not discrete"
      if length > design.limits.maxLeaves then invalid "slice exceeds scalar-leaf resource bound"
      if length == 0 then return ← base.region 0 (some bounds)
      let start ← indexOffset source bounds.left
      discard <| indexOffset source bounds.right
      base.region start (some bounds)
    | _ => errorAt expression.origin .invalidPortMap "port actual or driver target is not a signal name"

/-- Select leaves of an elaborated object or procedure formal. For
driver discovery stop at the longest static prefix. A signal used as an
index can have an initial value without being a static selector. -/
def selectSignal (design : Design) (owner : InstanceId) (expression : Expr)
    (aliases : List (DeclId × BoundExpr) := []) (strict : Bool := true)
    (views : List (DeclId × Selected) := []) : Result Selected :=
  if strict && !staticName design.limits.maxDepth expression then
    errorAt expression.origin .invalidPortMap "direct signal connection requires a static name"
  else select views design.limits.maxDepth design owner aliases strict expression

/-- Form one signal parameter view from independently selected names.
Order follows the formal, including descending indices. No values are copied. -/
def selectParameter (design : Design) (owner : InstanceId) (actual : Expr)
    (views : List (DeclId × Selected)) : Result Selected := do
  let .aggregate _ := actual.term | return ← selectSignal design owner actual (views := views)
  let some sid := actual.subtype | errorAt actual.origin .invalidCore "missing parameter bounds"
  let subtype ← specialize design owner sid
  let parts ← (actualParts actual).mapM fun part => selectSignal design owner part (views := views)
  let leaves := parts.flatMap (·.leaves)
  unless leaves.length == leafCount 1024 subtype do
    errorAt actual.origin .typeMismatch "signal parameter width mismatch"
  return {subtype, leaves}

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

/-- Expose a signal parameter with the formal's index labels. The
driver pass and the process compiler must select the same physical
leaves when a constrained formal reverses the actual's index direction. -/
def Selected.parameter (view : Selected) (design : Design) (owner : InstanceId)
    (sid : SubtypeId) (origin : Origin) : Result Selected := do
  let subtype ← specialize design owner sid (some view.subtype)
  unless compatible 1024 subtype view.subtype do
    errorAt origin .typeMismatch "signal parameter dimensions do not match the actual"
  return {view with subtype}

/-- A resolution function applies either to a single leaf or to a
composite ancestor. Field and element indications descend one level
before applying. Unmentioned fields retain their own subtype resolution. -/
def leafResolution (design : Design) (leaf : SignalLeaf) :
    Option (DeclId × SubtypeInstance × List Nat) := do
  let object ← design.objects[leaf.object.index]?
  let library := design.program.behavior.library
  let mut subtype := object.subtype
  let mut path := leaf.path
  let mut inherited : Option Resolution := none
  for _ in [:design.limits.maxDepth] do
    let indication := inherited <|> library.subtypes[subtype.template.index]!.resolution
    if let some (.function_ id) := indication then
      return (id, subtype, leaf.path.take (leaf.path.length - path.length))
    let position ← path.head?
    if !subtype.indices.isEmpty then
      path := path.drop subtype.indices.length
      inherited := match indication with
        | some (.element child) => some child
        | _ => none
      subtype ← subtype.components.head?
    else
      path := path.tail
      let .record fields := library.types[subtype.type.template.index]!.shape | none
      let (field, _) ← fields[position]?
      inherited := match indication with
        | some (.record entries) => entries.lookup field
        | _ => none
      subtype ← subtype.components[position]?
  none

/-- Only sources sharing a resolution boundary may drive the same leaf. -/
def resolvedLeaf (design : Design) (leaf : SignalLeaf) : Bool :=
  (leafResolution design leaf).isSome

end LeanVHDL.ResolvedCore.Semantic.Concurrent

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

/-- Generic constants also have selectable scalar subelements, but no drivers. -/
def selectFormal (design : Design) (owner : InstanceId) (expression : Expr) : Result Selected := do
  let some declaration := denotedObject expression | errorAt expression.origin .invalidPortMap "formal is not an object name"
  let some id := findObject design owner declaration | errorAt expression.origin .invalidPortMap "formal object is not elaborated"
  let temporary := {design with objects := design.objects.modify id.index (fun object => {object with class_ := .signal})}
  selectSignal temporary owner expression

/-- Split an already checked value in the same order as `objectLeaves`.
A matrix stores one element per index tuple. A nested array stores one array per element. -/
def flattenValue : Nat → SubtypeInstance → Value → Result (List Value)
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

/-- Consume one value from a scalar stream. Returning the remaining suffix
lets a record contain several arrays, including zero-length fields. -/
def rebuildValue : Nat → SubtypeInstance → List Value → Result (Value × List Value)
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
        result := value :: result
      return (.array result.reverse,rest)
    else if !subtype.components.isEmpty then
      let mut rest := values
      let mut result := []
      for child in subtype.components do
        let (value,tail) ← rebuildValue fuel child rest
        rest := tail
        result := value :: result
      return (.record result.reverse,rest)
    else
      let value::rest := values | errorAt {} .invalidCore "incomplete scalar value list"
      return (value,rest)

/-- Replace only the named leaves in the current value of a formal.
Sequential calls retain unrelated associations on the same formal. -/
def updateSelection (design : Design) (object : ObjectId) (selected : Selected) (value : Value)
    (current : Option Value := none) : Result (Option Value) := do
  let source := design.objects[object.index]!
  let some initial := current <|> source.initial | return none
  let leaves ← objectLeaves design object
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
