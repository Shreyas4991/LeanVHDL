/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.CircuitIR.Connections
import LeanVHDL.CircuitIR.Netlist.Model

/-!
# From scheduled gates to typed circuits

This module builds a typed circuit from a checked netlist and relates its behavior to the
executable Boolean evaluator. Each stage gathers the inputs of one gate, evaluates its
primitive and updates the destination wire while passing other wires through.

`Checked.trace` recovers internal wire histories from a circuit execution.
`Checked.zero_denote_iff` relates the circuit under a zero-delay policy to pointwise
evaluation of the same netlist.
-/

namespace LeanVHDL.CircuitIR.Netlist
open ResolvedCore Timing

/-- Give each internal wire the metadata of its driving leaf. -/
abbrev Program.environment (p : Program) : Interface := {
  Port := Fin p.nets.size, Value := fun _ => Bool,
  info := fun pin => p.nets[pin].source.info }

abbrev Program.inputSignature (p : Program) : Interface := {
  Port := Fin p.inputs.size, Value := fun _ => Bool, info := fun pin => p.inputs[pin].info }

abbrev Program.outputSignature (p : Program) : Interface := {
  Port := Fin p.outputs.size, Value := fun _ => Bool, info := fun pin => p.outputs[pin].info }

abbrev Policy (p : Program) := (gate : Gate p.nets.size) → gate.expression.Pin → DelayWindow

def Formula.Holds (e : Formula n) (delay : e.Pin → DelayWindow)
    (inputs : History (Fin n → Bool)) (output : History Bool) : Prop :=
  ∀ t, ∃ sample : e.Pin → Time,
    (∀ pin, (delay pin).Samples t (sample pin)) ∧
    output t = e.eval (fun pin => inputs (sample pin) (e.net pin))

def Gate.cell (p : Program) (policy : Policy p) (g : Gate p.nets.size) :
    Combinational g.expression.signature (Interface.singleton Bool g.output) where
  info := g.info
  logic := fun values _ => g.expression.eval values
  delay := fun pin _ => policy g pin

def Gate.gather (p : Program) (g : Gate p.nets.size) :
    Wiring p.environment (p.environment.tensor g.expression.signature) :=
  ⟨fun pin => match pin with
    | .inl net => Source.port (input := p.environment) net
    | .inr port => Source.port (input := p.environment) (g.expression.net port)⟩

def Gate.write (p : Program) (g : Gate p.nets.size) :
    Wiring (p.environment.tensor (Interface.singleton Bool g.output)) p.environment :=
  ⟨fun net => if net = g.target then
      Source.port (input := p.environment.tensor (Interface.singleton Bool g.output)) (.inr ())
    else Source.port (input := p.environment.tensor (Interface.singleton Bool g.output)) (.inl net)⟩

def Gate.circuit (p : Program) (policy : Policy p) (g : Gate p.nets.size) :
    Circuit Cell p.environment p.environment :=
  (Circuit.wire (g.gather p)).comp
    (((Circuit.wire (Wiring.identity p.environment)).tensor
      (.primitive (.sampled (g.cell p policy)))).comp (.wire (g.write p)))

def run (p : Program) (policy : Policy p) : List (Gate p.nets.size) →
    Circuit Cell p.environment p.environment
  | [] => .wire (Wiring.identity p.environment)
  | g :: rest => (g.circuit p policy).comp (run p policy rest)

def Program.initialize (p : Program) : Wiring p.inputSignature p.environment :=
  ⟨fun net => match p.input? net with
    | some input => Source.port (input := p.inputSignature) input
    | none => .constant ((p.seeds.find? (fun seed => seed.1 == net)).map Prod.snd |>.getD false)⟩

def Program.project (p : Program) : Wiring p.environment p.outputSignature :=
  ⟨fun output => Source.port (input := p.environment) p.outputs[output].net⟩

/-- The returned circuit's structure comes entirely from the generated plan;
the only external parameter is the assumed timing contract for each source gate. -/
def Checked.circuit (checked : Checked) (policy : Policy checked.program) :
    Circuit Cell checked.program.inputSignature checked.program.outputSignature :=
  .named checked.program.info
    ((Circuit.wire checked.program.initialize).comp
      ((run checked.program policy checked.program.gates).comp (.wire checked.program.project)))

theorem run_feedForward (p : Program) (policy : Policy p) (gates : List (Gate p.nets.size)) :
    (run p policy gates).FeedForward := by
  induction gates with
  | nil => trivial
  | cons g rest ih => simpa [run, Gate.circuit, Circuit.FeedForward] using ih

theorem Checked.receptive (checked : Checked) (policy : Policy checked.program) :
    Behavior.Receptive ((checked.circuit policy).denote Cell.denote) := by
  apply Circuit.denote_receptive Cell.denote Cell.receptive
  exact ⟨trivial, run_feedForward _ _ _ , trivial⟩

/-- Untimed Boolean evaluation for differential tests. Timing proofs use the
relational interpretation of `Checked.circuit`, not this evaluator. -/
def Gate.eval (g : Gate n) (values : Fin n → Bool) : Fin n → Bool :=
  let output := g.expression.eval (fun pin => values (g.expression.net pin))
  fun net => if net = g.target then output else values net

def Program.eval (p : Program) (input : p.inputSignature.Bundle) : p.outputSignature.Bundle :=
  let initial := p.initialize.apply input
  let final := p.gates.foldl (fun values g => g.eval values) initial
  p.project.apply final

abbrev zeroPolicy (p : Program) : Policy p := fun _ _ => DelayWindow.exact 0 (le_refl _)

def Step (p : Program) (policy : Policy p) (g : Gate p.nets.size)
    (before after : History p.environment.Bundle) : Prop :=
  g.expression.Holds (policy g) before (fun t => after t g.target) ∧
  ∀ net, net ≠ g.target → ∀ t, after t net = before t net

theorem Gate.circuit_iff (p : Program) (policy : Policy p) (g : Gate p.nets.size)
    (x y : History p.environment.Bundle) :
    (g.circuit p policy).denote Cell.denote x y ↔ Step p policy g x y := by
  constructor
  · rintro ⟨fork, hfork, middle, ⟨keep, cell⟩, write⟩
    change fork = History.map (g.gather p).apply x at hfork
    subst fork
    change y = History.map (g.write p).apply middle at write
    have kept : ∀ t net, middle t (.inl net) = x t net :=
      fun t net => congrArg (fun history => history t net) keep
    constructor
    · intro t
      obtain ⟨sample, bounds, result⟩ := cell t ()
      refine ⟨sample, bounds, ?_⟩
      rw [write]
      simpa [History.map, Gate.write, Gate.gather, Gate.cell,
        Interface.right, Wiring.apply, Source.read] using result
    · intro net different t
      rw [write]
      simpa [History.map, Gate.write, Wiring.apply, Source.read, different] using kept t net
  · rintro ⟨cell, frame⟩
    refine ⟨History.map (g.gather p).apply x, rfl,
      joinHistories x (fun t _ => y t g.target), ⟨rfl, ?_⟩, ?_⟩
    · intro t output
      cases output
      exact cell t
    · funext t net
      by_cases h : net = g.target
      · subst net
        simp [History.map, Gate.write, Wiring.apply, Source.read, joinHistories, Interface.join]
      · simpa [History.map, Gate.write, Wiring.apply, Source.read, joinHistories,
          Interface.join, h] using frame net h t

inductive Execution (p : Program) (policy : Policy p) : List (Gate p.nets.size) →
    History p.environment.Bundle → History p.environment.Bundle → Prop where
  | nil (x) : Execution p policy [] x x
  | cons {x middle y} {g rest} (step : Step p policy g x middle)
      (tail : Execution p policy rest middle y) : Execution p policy (g :: rest) x y

theorem run_iff (p : Program) (policy : Policy p) (gates : List (Gate p.nets.size))
    (x y : History p.environment.Bundle) :
    (run p policy gates).denote Cell.denote x y ↔ Execution p policy gates x y := by
  induction gates generalizing x y with
  | nil =>
    constructor
    · intro h; exact h ▸ Execution.nil x
    · intro h; cases h; rfl
  | cons g rest ih =>
    constructor
    · rintro ⟨middle, first, tail⟩
      exact .cons ((g.circuit_iff p policy x middle).mp first) ((ih middle y).mp tail)
    · intro h
      cases h with
      | cons step tail => exact ⟨_, (g.circuit_iff p policy _ _).mpr step, (ih _ _).mpr tail⟩

theorem Execution.preserves {p : Program} {policy : Policy p} {gates x y}
    (h : Execution p policy gates x y) (pin : Fin p.nets.size)
    (unchanged : ∀ g ∈ gates, g.target ≠ pin) : ∀ t, y t pin = x t pin := by
  induction h with
  | nil => intro t; rfl
  | @cons x middle y g rest step tail ih =>
    intro t
    exact (ih (fun gate member => unchanged gate (List.mem_cons_of_mem _ member)) t).trans
      (step.2 pin (Ne.symm (unchanged g List.mem_cons_self)) t)

def AllGates (p : Program) (policy : Policy p) (values : History p.environment.Bundle) : Prop :=
  ∀ g ∈ p.gates, g.expression.Holds (policy g) values (fun t => values t g.target)

theorem Formula.Holds.congr {e : Formula n} {delay : e.Pin → DelayWindow}
    {x x' : History (Fin n → Bool)} {y y' : History Bool}
    (h : e.Holds delay x y)
    (inputs : ∀ pin t, x t (e.net pin) = x' t (e.net pin)) (outputs : y = y') :
    e.Holds delay x' y' := by
  subst y'
  intro t
  obtain ⟨sample, bounds, result⟩ := h t
  refine ⟨sample, bounds, ?_⟩
  rw [result]
  exact congrArg e.eval (funext (fun pin => inputs pin _))

theorem Formula.Holds.evaluates_zero {e : Formula n}
    {x : History (Fin n → Bool)} {y : History Bool}
    (h : e.Holds (fun _ => DelayWindow.exact 0 (le_refl _)) x y) (t : Time) :
    y t = e.eval (fun pin => x t (e.net pin)) := by
  obtain ⟨sample, bounds, result⟩ := h t
  have samples : ∀ pin, sample pin = t := by
    intro pin
    have bound := bounds pin
    dsimp [DelayWindow.Samples, DelayWindow.exact] at bound
    linarith [bound.1, bound.2]
  exact result.trans (congrArg e.eval (funext
    (fun pin => congrArg (fun s => x s (e.net pin)) (samples pin))))

theorem Execution.zero_eval {p : Program} {gates x y}
    (h : Execution p (zeroPolicy p) gates x y) (t : Time) :
    y t = gates.foldl (fun values g => g.eval values) (x t) := by
  induction h with
  | nil => rfl
  | @cons before middle after g rest step tail ih =>
    have middle_eq : middle t = g.eval (before t) := by
      funext pin
      by_cases same : pin = g.target
      · subst pin
        simpa [Gate.eval] using step.1.evaluates_zero t
      · simpa [Gate.eval, same] using step.2 pin same t
    exact ih.trans (congrArg (fun values => rest.foldl (fun values gate => gate.eval values) values)
      middle_eq)

theorem Execution.contracts {p : Program} {policy : Policy p} {gates x y}
    (h : Execution p policy gates x y) (ordered : FutureSafe gates) :
    ∀ g ∈ gates, g.expression.Holds (policy g) y (fun t => y t g.target) := by
  induction h with
  | nil => simp
  | @cons x middle y head rest step tail ih =>
    intro g member
    rcases List.mem_cons.mp member with equal | later
    · subst g
      apply step.1.congr
      · intro pin t
        have mem := head.expression.net_mem pin
        have different : head.expression.net pin ≠ head.target := by
          intro eq
          exact ordered.1 (eq ▸ mem)
        exact (step.2 _ different t).symm.trans
          (tail.preserves _ (fun later member => (ordered.2.1 later member).2 _ mem) t).symm
      · funext t
        exact (tail.preserves _ (fun later member => (ordered.2.1 later member).1) t).symm
    · exact ih ordered.2.2 g later

theorem Checked.connected (checked : Checked) (c : Semantic.Concurrent.Connection)
    (member : c ∈ checked.program.source.design.connections.toList) :
    checked.program.Connected c.formal c.actual := checked.links c member

theorem Program.Connected.symm {p : Program} {a b} (h : p.Connected a b) :
    p.Connected b a := by rcases h with ⟨pin, ha, hb⟩; exact ⟨pin, hb, ha⟩

theorem Program.Connected.trans {p : Program} {a b c}
    (ab : p.Connected a b) (bc : p.Connected b c) : p.Connected a c := by
  rcases ab with ⟨first, ha, hb⟩
  rcases bc with ⟨second, hb', hc⟩
  have : first = second := Option.some.inj (hb.symm.trans hb')
  subst second
  exact ⟨first, ha, hc⟩

theorem Program.Connected.histories {p : Program} {a b} (h : p.Connected a b)
    (values : History p.environment.Bundle) :
    Option.map (α := Fin p.nets.size) (β := History Bool)
      (fun pin t => values t pin) (p.net? a) =
    Option.map (α := Fin p.nets.size) (β := History Bool)
      (fun pin t => values t pin) (p.net? b) := by
  rcases h with ⟨pin, ha, hb⟩
  rw [ha, hb]

theorem Program.Connected.net_eq {p : Program} {a b} (h : p.Connected a b)
    {first second : Fin p.nets.size} (ha : p.net? a = some first)
    (hb : p.net? b = some second) : first = second := by
  rcases h with ⟨pin, ha', hb'⟩
  exact (Option.some.inj (ha.symm.trans ha')).trans
    (Option.some.inj (hb'.symm.trans hb))

theorem Program.Connected.read_eq {p : Program} {a b} (h : p.Connected a b)
    {first second : Fin p.nets.size} (ha : p.net? a = some first)
    (hb : p.net? b = some second) (values : History p.environment.Bundle) :
    (fun t => values t first) = (fun t => values t second) := by
  rw [h.net_eq ha hb]

theorem Checked.trace (checked : Checked) (policy : Policy checked.program)
    {x : History checked.program.inputSignature.Bundle}
    {y : History checked.program.outputSignature.Bundle}
    (h : (checked.circuit policy).denote Cell.denote x y) :
    ∃ values : History checked.program.environment.Bundle,
      AllGates checked.program policy values ∧
      (∀ t i, values t checked.program.inputs[i].net = x t i) ∧
      (∀ t o, y t o = values t checked.program.outputs[o].net) := by
  obtain ⟨initial, init, final, run, project⟩ := h
  have execution := (run_iff checked.program policy _ _ _).mp run
  refine ⟨final, execution.contracts checked.ordered, ?_, ?_⟩
  · intro t i
    have mem : checked.program.inputs[i] ∈ checked.program.inputs.toList :=
      Array.getElem_mem_toList i.isLt
    have preserved := execution.preserves checked.program.inputs[i].net
      (fun g member => checked.readOnly g member _ mem) t
    rw [preserved]
    change initial = History.map checked.program.initialize.apply x at init
    rw [init]
    dsimp only [History.map, Wiring.apply, Program.initialize]
    rw [checked.inputs i]
    rfl
  · intro t o
    exact congrArg (fun history => history t o) project

/-- The executable evaluator used by the GHDL differential test agrees exactly
with the actual generated arrow circuit when all assumed delays are zero. -/
theorem Checked.zero_denote_iff (checked : Checked)
    (x : History checked.program.inputSignature.Bundle)
    (y : History checked.program.outputSignature.Bundle) :
    (checked.circuit (zeroPolicy checked.program)).denote Cell.denote x y ↔
      y = History.map checked.program.eval x := by
  have sound {output} (h : (checked.circuit (zeroPolicy checked.program)).denote
      Cell.denote x output) : output = History.map checked.program.eval x := by
    obtain ⟨initial, init, final, run, project⟩ := h
    have execution := (run_iff checked.program (zeroPolicy checked.program) _ _ _).mp run
    funext t o
    have evaluated := execution.zero_eval t
    have initialized := congrArg (fun history => history t) init
    have projected := congrArg (fun history => history t o) project
    change output t o = final t checked.program.outputs[o].net at projected
    rw [projected, evaluated, initialized]
    rfl
  constructor
  · exact sound
  · intro target
    obtain ⟨output, execution⟩ := checked.receptive (zeroPolicy checked.program) x
    have same := (sound execution).trans target.symm
    exact same ▸ execution

end LeanVHDL.CircuitIR.Netlist
