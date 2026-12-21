/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Basic

/-!
# Waveforms for composite signals

A record contributes one row per displayed field. Arrays contribute rows
labelled by their VHDL indices, except that bit and logic vectors remain
buses. The simulator retains whole values and one event per changed object.
The viewer and VCD exporter share the projection into sparse row histories.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value
open ResolvedCore.Semantic

/-- Literal names for the waveform legend, in enumeration order. -/
private def labels (library : Library) (type : TypeId) : Array String :=
  match library.types[type.index]!.shape with
  | .enumeration entries => entries.toArray.map fun
    | .characterLiteral ch => String.singleton ch
    | literal => literal.spelling
  | _ => #[]

/-- Convert each ordinal back to its declared integer or enumeration index.
The last dimension varies fastest in both the trace and the driver layout. -/
private def indexLabels (library : Library) (indices : List SubtypeId)
    (bounds : List Concurrent.Bounds) (origin : Origin) : Result (Array String) := do
  let mut tuples := #[""]
  for sid in indices, range in bounds do
    let some first := rank? range.left | errorAt origin .invalidCore "non-discrete array index"
    let some size := range.length | errorAt origin .invalidCore "missing array bounds"
    let literals := labels library library.subtypes[sid.index]!.base
    let mut next := #[]
    for prior in tuples do
      for n in [:size] do
        let index := if range.direction == .to then first + n else first - n
        let text := literals[index.toNat]?.getD (toString index)
        next := next.push (if prior.isEmpty then text else prior ++ "," ++ text)
    tuples := next
  return tuples

/-- Compute the display layout once from the elaborated subtype. A matrix
has one flat ordinal per tuple, while an array of arrays has two steps. -/
def signalParts (library : Library) (origin : Origin) :
    Nat → Concurrent.SubtypeInstance → Result (Array SignalPart)
  | 0, _ => errorAt origin .unsupported "signal exceeds composite depth"
  | fuel + 1, subtype => do
    let type := subtype.type.template
    let mut parts := #[]
    match library.types[type.index]!.shape with
    | .record fields =>
      for (id, _) in fields, child in subtype.components, i in [:fields.length] do
        let name := (← library.names.getDeclaration id).name.spelling
        for part in ← signalParts library origin fuel child do
          parts := parts.push {part with
            suffix := "." ++ name ++ part.suffix,
            positions := i :: part.positions}
    | .array indices _ =>
      if Builtin.packedVector type || Floating.isFloat library type || (Fixed.signed? library type).isSome then
        let [range] := subtype.indices | errorAt origin .invalidCore "missing vector bounds"
        let some left := rank? range.left | errorAt origin .invalidCore "missing left bound"
        let some right := rank? range.right | errorAt origin .invalidCore "missing right bound"
        let element := subtype.components.head!.type.template
        return #[{
          suffix := "", positions := [], type := subtype.type, literals := labels library element,
          vectorRange := some {left, right, ascending := range.direction == .to}}]
      let tuples ← indexLabels library indices subtype.indices origin
      let children ← signalParts library origin fuel subtype.components.head!
      for tuple in tuples, i in [:tuples.size] do
        for part in children do
          parts := parts.push {part with
            suffix := "(" ++ tuple ++ ")" ++ part.suffix,
            positions := i :: part.positions}
    | _ =>
      unless scalar library type do errorAt origin .unsupported "unsupported signal element type"
      return #[{suffix := "", positions := [], type := subtype.type, literals := labels library type}]
    return parts

/-- Traverse a whole value once, stopping at bus boundaries. Compare
paths so an empty array before a bus never consumes the bus's row. -/
private def rowValues (parts : Array SignalPart) (value : Value) : Except String (Array Value) := do
  let rec visit (fuel : Nat) (path : List Nat) (rows : Array Value) (value : Value) : Except String (Array Value) := do
    if parts[rows.size]?.any (·.positions == path.reverse) then return rows.push value
    let fuel + 1 := fuel | throw "waveform nesting exceeds depth limit"
    match value with
    | .record fields | .array fields =>
      let mut children := rows
      for field in fields, i in [:fields.length] do
        children ← visit fuel (i :: path) children field
      return children
    | _ => throw "unexpected scalar in composite waveform"
  let rows ← visit 1024 [] #[] value
  unless rows.size == parts.size do throw "waveform layout does not match composite value"
  return rows

/-- Expand rows only at the display boundary. IDs for projected rows
start above the largest native signal ID and are local to the result.
A sibling's event never creates a redundant sample on an unchanged row. -/
def Trace.waveforms (trace : Trace) : Except String Trace := do
  unless trace.signals.any (·.parts.isSome) do return trace
  let mut next := trace.signals.foldl (fun n s => max n (s.object.index + 1)) 0
  let mut signals := #[]
  let mut layout : Std.HashMap Nat (Nat × Array SignalPart) := {}
  for signal in trace.signals do
    let some parts := signal.parts | do
      signals := signals.push signal
      continue
    layout := layout.insert signal.object.index (signals.size, parts)
    for part in parts, initial in ← rowValues parts signal.initial do
      signals := signals.push {signal with
        object := ⟨next⟩, parts := none,
        name := signal.name ++ part.suffix, path := signal.path ++ part.suffix,
        initial, type := part.type, literals := part.literals,
        vectorRange := part.vectorRange}
      next := next + 1
  let mut previous := signals.map (·.initial)
  let mut events := #[]
  for event in trace.events do
    let some (start, parts) := layout[event.object.index]? | do
      events := events.push event
      continue
    for value in ← rowValues parts event.value, i in [start:start + parts.size] do
      if previous[i]! != value then
        events := events.push {event with object := signals[i]!.object, value}
        previous := previous.set! i value
  return {trace with signals, events}

end LeanVHDL.Simulation
