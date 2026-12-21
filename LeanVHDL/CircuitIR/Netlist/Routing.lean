/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.CircuitIR.Netlist.Model

/-!
# Routing the inputs and outputs of a Boolean netlist

An extracted program has a slot for each net. The initial wiring places the
external inputs and constant seeds into those slots. Each gate reads its
operands from the slots and writes one result. The output wiring selects
the values to return in the order of the VHDL ports.

The connection lemmas identify the shared slot for two views of a signal
across an elaborated port map.
-/

namespace LeanVHDL.CircuitIR.Netlist

open ResolvedCore

/-- Give each internal wire the metadata of its driving leaf. -/
abbrev Program.environment (p : Program) : Interface := {
  Port := Fin p.nets.size, Value := fun _ => Bool,
  info := fun pin => p.nets[pin].source.info }

/-- External inputs in flattened declaration order. -/
abbrev Program.inputSignature (p : Program) : Interface := {
  Port := Fin p.inputs.size, Value := fun _ => Bool, info := fun pin => p.inputs[pin].info }

/-- External outputs in flattened declaration order. -/
abbrev Program.outputSignature (p : Program) : Interface := {
  Port := Fin p.outputs.size, Value := fun _ => Bool, info := fun pin => p.outputs[pin].info }

/-- Expose the gate operands alongside the unmodified net values. -/
def Gate.gather (p : Program) (g : Gate p.nets.size) :
    Wiring p.environment (p.environment.tensor g.expression.signature) :=
  ⟨fun pin => match pin with
    | .inl net => Source.port (input := p.environment) net
    | .inr port => Source.port (input := p.environment) (g.expression.net port)⟩

/-- Replace the target slot with the result of a single gate. -/
def Gate.write (p : Program) (g : Gate p.nets.size) :
    Wiring (p.environment.tensor (Interface.singleton Bool g.output)) p.environment :=
  ⟨fun net => if net = g.target then
      Source.port (input := p.environment.tensor (Interface.singleton Bool g.output)) (.inr ())
    else Source.port (input := p.environment.tensor (Interface.singleton Bool g.output)) (.inl net)⟩

/-- Supply input and seed values before the first gate runs.
The checked schedule ensures that a gate never reads an uninitialized slot. -/
def Program.initialize (p : Program) : Wiring p.inputSignature p.environment :=
  ⟨fun net => match p.input? net with
    | some input => Source.port (input := p.inputSignature) input
    | none => .constant ((p.seeds.find? (fun seed => seed.1 == net)).map Prod.snd |>.getD false)⟩

/-- Read the net supplying each top-level output. -/
def Program.project (p : Program) : Wiring p.environment p.outputSignature :=
  ⟨fun output => Source.port (input := p.environment) p.outputs[output].net⟩

/-- Every elaborated port association shares a net with its actual. -/
theorem Checked.connected (checked : Checked) (c : Semantic.Concurrent.Connection)
    (member : c ∈ checked.program.source.design.connections.toList) :
    checked.program.Connected c.formal c.actual := checked.links c member

/-- Either view can be used to identify a shared net. -/
theorem Program.Connected.symm {p : Program} {a b} (h : p.Connected a b) :
    p.Connected b a := by
  rcases h with ⟨pin, ha, hb⟩
  exact ⟨pin, hb, ha⟩

/-- Connection through a common view preserves net identity. -/
theorem Program.Connected.trans {p : Program} {a b c}
    (ab : p.Connected a b) (bc : p.Connected b c) : p.Connected a c := by
  rcases ab with ⟨first, ha, hb⟩
  rcases bc with ⟨second, hb', hc⟩
  have : first = second := Option.some.inj (hb.symm.trans hb')
  subst second
  exact ⟨first, ha, hc⟩

/-- Two successful lookups of connected leaves yield the same slot. -/
theorem Program.Connected.net_eq {p : Program} {a b} (h : p.Connected a b)
    {first second : Fin p.nets.size} (ha : p.net? a = some first)
    (hb : p.net? b = some second) : first = second := by
  rcases h with ⟨pin, ha', hb'⟩
  exact (Option.some.inj (ha.symm.trans ha')).trans
    (Option.some.inj (hb'.symm.trans hb))

end LeanVHDL.CircuitIR.Netlist
