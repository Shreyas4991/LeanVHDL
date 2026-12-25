/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

/-!
# Reference model for two masters sharing memory

The model chooses a winner from two ordered request queues. At each grant
it predicts the completion edge from the schedule of pauses. Writes merge
bytes numerically and become visible only on completion. The generated
tests compare every edge, including the cycles with no response.
-/

namespace LeanVHDLTest.SharedMemory

/-- Two independent request sources. -/
inductive Master where
  /-- First choice after reset. -/
  | a
  /-- First choice after A completes a transfer. -/
  | b
  deriving BEq

/-- One command stays at the head of its queue until completion or cancellation. -/
structure Command where
  /-- Earliest offer edge, numbered from one after the initial reset. -/
  earliest : Nat := 1
  /-- Word address in the eight-entry memory. -/
  address : Fin 8
  /-- A read has no mask. A zero mask is a valid write that changes no bytes. -/
  mask : Option (Fin 16) := none
  /-- Write payload with lane zero in the least significant byte. -/
  data : UInt32 := 0

/-- A finite traffic schedule. Cycle zero always resets the design. -/
structure Traffic where
  /-- Requests from the first master, in program order. -/
  a : List Command
  /-- Requests from the second master, in program order. -/
  b : List Command
  /-- Cycles that suspend service of an outstanding transaction. -/
  pauses : List Nat := []
  /-- Additional reset edges. Only an already granted request is discarded. -/
  resets : List Nat := []

/-- Inputs before a rising edge and the expected outputs after it settles. -/
structure Sample where
  /-- Synchronous reset at this edge. -/
  reset : Bool
  /-- Freeze progress on an outstanding request. -/
  stall : Bool
  /-- Request presented by A. -/
  a : Option Command
  /-- Request presented by B. -/
  b : Option Command
  /-- Owner after the edge, including any stalled cycles. -/
  owner : Option Master
  /-- Only this master's acknowledgement must be high, if any. -/
  response : Option Master
  /-- Last read result visible to A. -/
  first : UInt32
  /-- Last read result visible to B. -/
  second : UInt32

/-- A grant and its absolute completion time. -/
private structure Grant where
  /-- Master holding the bus. -/
  master : Master
  /-- Command sampled on the grant edge. -/
  request : Command
  /-- First edge at which the required service cycles have elapsed. -/
  due : Nat

/-- Model state between edges. Reset preserves committed RAM contents. -/
private structure State where
  /-- Remaining commands from both masters and the test timing. -/
  traffic : Traffic
  /-- Master that most recently completed an operation. -/
  previous : Master := .b
  /-- One outstanding command at most. -/
  pending : Option Grant := none
  /-- Contents indexed by word address. -/
  memory : Fin 8 → UInt32 := fun _ => 0
  /-- Latest read by A. -/
  first : UInt32 := 0
  /-- Latest read by B. -/
  second : UInt32 := 0

/-- Expand four byte enables into a word mask, then merge the two words. -/
private def merge (old data : UInt32) (enables : Fin 16) : UInt32 := Id.run do
  let mut mask : UInt32 := 0
  for lane in [:4] do
    if enables.val.testBit lane then mask := mask ||| (0xff <<< (8 * lane).toUInt32)
  return (old &&& ~~~mask) ||| (data &&& mask)

/-- A transfer needs between one and four service edges. Skipping every
listed pause still leaves at least four candidates in this interval. -/
private def completion (cycle : Nat) (pauses : List Nat) (address : Fin 8) : Nat :=
  let edges := List.range' (cycle + 1) (4 + pauses.length)
  (edges.filter fun n => !pauses.contains n)[address.val % 4]!

/-- Ignore future requests even when their queue is otherwise ready. -/
private def offer (cycle : Nat) (queue : List Command) : Option Command :=
  queue.head?.filter (·.earliest ≤ cycle)

/-- Break ties by choosing the master that did not just complete a transfer. -/
private def choose (previous : Master) (a b : Option Command) : Option (Master × Command) :=
  match a, b with
  | some x, some y => if previous == .a then some (.b, y) else some (.a, x)
  | some x, none => some (.a, x)
  | none, some y => some (.b, y)
  | none, none => none

/-- Retire only the granted command. An unselected contender keeps its place. -/
private def retire (s : State) (master : Master) : State :=
  let traffic := match master with
    | .a => {s.traffic with a := s.traffic.a.drop 1}
    | .b => {s.traffic with b := s.traffic.b.drop 1}
  {s with traffic, previous := master, pending := none}

/-- Commit one write or update only the requesting master's read register. -/
private def commit (s : State) (g : Grant) : State :=
  let next := retire s g.master
  let addr := g.request.address
  let old := s.memory addr
  match g.request.mask with
  | some mask =>
    let value := merge old g.request.data mask
    {next with memory := fun i => if i == addr then value else s.memory i}
  | none => match g.master with
    | .a => {next with first := old}
    | .b => {next with second := old}

/-- Reset wins over a response, including on the scheduled completion edge. -/
private def advance (s : State) (cycle : Nat) (reset : Bool) (a b : Option Command) :
    State × Option Master := Id.run do
  if reset then
    let next := s.pending.elim s fun g => retire s g.master
    return ({traffic := next.traffic, memory := s.memory}, none)
  if let some g := s.pending then
    if cycle == g.due then return (commit s g, some g.master)
    return (s, none)
  let some (master, request) := choose s.previous a b | return (s, none)
  let due := completion cycle s.traffic.pauses request.address
  return ({s with pending := some {master, request, due}}, none)

/-- Include an idle edge after the last response to check that acknowledgements
clear. Bound the calculation using the latest arrival and worst service time. -/
def predict (traffic : Traffic) : Except String (Array Sample) := do
  let requests := traffic.a ++ traffic.b
  let last := requests.foldl (fun n r => max n r.earliest) 0
  let limit := last + 5 * requests.length + traffic.pauses.length + traffic.resets.length + 2
  let mut s : State := {traffic}
  let mut samples := #[]
  for cycle in [:limit] do
    let a := offer cycle s.traffic.a
    let b := offer cycle s.traffic.b
    let reset := cycle == 0 || traffic.resets.contains cycle
    let (next, response) := advance s cycle reset a b
    samples := samples.push {
      reset, stall := traffic.pauses.contains cycle, a, b, owner := next.pending.map (·.master)
      response, first := next.first, second := next.second }
    if cycle > 0 && s.traffic.a.isEmpty && s.traffic.b.isEmpty then return samples
    s := next
  throw "shared memory schedule failed to drain"

end LeanVHDLTest.SharedMemory
