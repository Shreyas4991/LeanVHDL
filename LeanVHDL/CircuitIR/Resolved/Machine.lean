/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Schedule
import LeanVHDL.CircuitIR.Source

/-!
# Observing and clocking a resolved circuit

A sample supplies ordinary inputs and external drivers. All active edges
observe the same settled data. Only after every register has sampled its
input are the new contributions resolved. This is a stable-sample model
with explicit driver state and no physical delays.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore

/-- Metadata of a single elaborated signal lane. -/
structure Signal where
  /-- Declaration and ordinal selection in the source design. -/
  leaf : Semantic.Concurrent.SignalLeaf
  /-- Name, location, original mode and bounds. -/
  info : PortInfo
  /-- True only for ports on the root entity. -/
  boundary : Bool
  /-- True for an IEEE resolved scalar, including vector elements. -/
  resolved : Bool
  /-- Default used to initialize each registered source separately. -/
  initial : Logic
  /-- A private readback for a connected bidirectional formal. -/
  readback : Bool := false
  deriving Inhabited

/-- An extracted graph retains the source behind every finite reference. -/
structure Machine where
  /-- Root component and elaborated declarations. -/
  source : Source.Snapshot
  /-- Scalar nets in object and ordinal order. -/
  signals : Array Signal
  /-- Signal read by a VHDL expression at each local name. -/
  effective : Fin signals.size → Fin signals.size
  /-- Drivers of the local value before any enclosing port resolution. -/
  graph : Graph signals.size
  /-- A checked instantaneous evaluation order. -/
  schedule : Checked graph

/-- A drive can release a line on a data path or at power-up. -/
def Machine.hasRelease (m : Machine) : Bool :=
  (List.finRange m.signals.size).any fun i =>
    (m.graph i).drivers.any fun d => d.data.releases || d.register.any (·.initial == .z)

/-- Nets corresponding to the externally supplied input or observable
output. Both lists include each bidirectional pin in declaration order. -/
def Machine.ports (m : Machine) (input : Bool) : List (Fin m.signals.size) :=
  (List.finRange m.signals.size).filter fun i =>
    let s := m.signals[i]
    s.boundary && (s.info.mode == .inout || (s.info.mode == .in_) == input)

/-- Expose a typed bundle for downstream interpretations of the circuit. -/
def Machine.interface (m : Machine) (input : Bool) (V : Type) : Interface where
  Port := Fin (m.ports input).length
  Value := fun _ => V
  info := fun i => m.signals[(m.ports input).get i].info

/-- Materialized contributions of the registers driving each signal. -/
abbrev RegisterFile (n : Nat) := Vector (List (SourceId n × Logic)) n

/-- Interpret the finite register table as a semantic state. Only
registered drivers inspect this function. -/
def RegisterFile.read (rows : RegisterFile n) : State n Logic :=
  fun i id => ((rows.get i).lookup id).getD .u

/-- A complete snapshot for sampling the next edge. -/
structure Sample (n : Nat) where
  /-- Previous settled levels, absent before the first sample. -/
  previous : Option (Vector Logic n) := none
  /-- Stored drives keyed by their target and source identities. -/
  storage : RegisterFile n

/-- Test the selected IEEE edge on a pair of settled clock levels. -/
def Register.active (r : Register n) (old current : Values n Logic) : Bool :=
  let a := old r.clock
  let b := current r.clock
  let edge := if r.rising then Logic.risingEdge else Logic.fallingEdge
  edge (a != b) a b

/-- Evaluate each active register against the same pre-edge observation. -/
def Register.sample (r : Register n) (old current : Values n Logic)
    (held : Logic) (data : Term n) : Logic :=
  if r.active old current then data.eval ieee current else held

/-- Materialize register values at each step so a long trace need not
retain the previous snapshots through a chain of deferred lookups. -/
private def registers (g : Graph n) (f : Fin n → Driver n → Register n → Logic) :
    RegisterFile n :=
  Vector.ofFn fun i : Fin n => (g i).drivers.filterMap fun d =>
    d.register.map fun r => (d.id, f i d r)

/-- Initial contributions are independent even on the same signal. -/
def Machine.start (m : Machine) : Sample m.signals.size :=
  {storage := registers m.graph fun _ _ r => r.initial}

/-- Sample all drivers simultaneously from the supplied pre-edge values. -/
def Machine.clock (m : Machine) (prior : Sample m.signals.size)
    (before : Values m.signals.size Logic) : RegisterFile m.signals.size :=
  match prior.previous with
  | none => prior.storage
  | some old => registers m.graph fun i d r =>
    r.sample old.get before (prior.storage.read i d.id) d.data

/-- The first observation establishes clock levels without inventing an edge. -/
def Machine.step (m : Machine) (prior : Sample m.signals.size)
    (env : Environment m.signals.size Logic) : Sample m.signals.size :=
  let before := m.schedule.snapshot ieee env prior.storage.read
  let storage := m.clock prior before.get
  {storage, previous := some (m.schedule.snapshot ieee env storage.read)}

/-- Read one external vector. A dot omits an external driver on a pad.
Z means a present driver supplying high impedance. -/
def Machine.stimulus (m : Machine) (text : String) :
    Except String (Environment m.signals.size Logic) := do
  let pins := m.ports true
  if text.length != pins.length then throw s!"expected {pins.length} input and pad levels"
  let mut levels := Array.replicate m.signals.size (none : Option Logic)
  for i in pins, ch in text.toList do
    if ch == '.' && m.signals[i].info.mode == .inout then continue
    let some v := Logic.ofChar? ch | throw s!"invalid IEEE logic level '{ch}'"
    levels := levels.set! i.val (some v)
  return {input := fun i => levels[i.val]!.getD .u, external := fun i => levels[i.val]!}

/-- Return the visible outputs, including each pad's resolved level. -/
def Machine.observe (m : Machine) (x : Values m.signals.size Logic) : String :=
  String.ofList ((m.ports false).map fun i => (x (m.effective i)).toChar)

/-- Run a finite input history, retaining all nine IEEE levels. -/
def Machine.run (m : Machine) (inputs : List String) : Except String (List String) := do
  let mut state := m.start
  let mut outputs := []
  for text in inputs do
    state := m.step state (← m.stimulus text)
    let some values := state.previous | throw "missing settled values"
    outputs := m.observe values.get :: outputs
  return outputs.reverse

/-- Single-vector evaluation requires a combinational design. -/
def Machine.eval (m : Machine) (input : String) : Except String String := do
  if (List.finRange m.signals.size).any (fun i => (m.graph i).drivers.any (·.register.isSome)) then
    throw "clocked circuit requires an input history"
  return m.observe (m.schedule.settle ieee (← m.stimulus input) m.start.storage.read)

end LeanVHDL.CircuitIR.Resolved
