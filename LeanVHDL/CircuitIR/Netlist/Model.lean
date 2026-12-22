/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.CircuitIR.Netlist.Word

/-!
# Nets, gates and evaluation order

A netlist program represents combinational logic as Boolean gates connected by named nets.
Each net records its source and the views through which the hierarchy refers to it. Each
gate retains the VHDL assignments that produced it.

`Checked` records the checks on routing and evaluation order. The schedule must make each
input available before its gate runs and preserve values needed by earlier stages.
-/

namespace LeanVHDL.CircuitIR.Netlist
open ResolvedCore

structure View where
  leaf : Semantic.Concurrent.SignalLeaf
  info : PortInfo
  deriving Repr, BEq, Inhabited

/-- A single-source Boolean net and the hierarchical names through which it can be read. -/
structure Net where
  /-- The leaf supplying this net's value, before port aliases are collapsed. -/
  source : View
  views : Array View
  deriving Repr, BEq, Inhabited

inductive Binary where
  | and | nand | or | nor | xor | xnor | eq | ne
  deriving Repr, BEq, DecidableEq

def Binary.apply : Binary → Bool → Bool → Bool
  | .and => (· && ·)
  | .nand => fun a b => !(a && b)
  | .or => (· || ·)
  | .nor => fun a b => !(a || b)
  | .xor => Bool.xor
  | .xnor => fun a b => !(Bool.xor a b)
  | .eq => (· == ·)
  | .ne => (· != ·)

/-- A Boolean equation with net identity and source metadata on each input. -/
inductive Formula (n : Nat) where
  | constant (value : Bool)
  | read (net : Fin n) (info : PortInfo)
  | not (value : Formula n)
  | binary (operator : Binary) (left right : Formula n)
  | choose (condition yes no : Formula n)
  /-- One result bit, numbered from the least significant end. -/
  | word (spec : WordSpec) (index : Nat) (pins : List (Fin n × PortInfo))
  deriving Repr, BEq, Inhabited

def Formula.Pin : Formula n → Type
  | .constant _ => Empty
  | .read .. => Unit
  | .word _ _ pins => Fin pins.length
  | .not value => value.Pin
  | .binary _ a b => a.Pin ⊕ b.Pin
  | .choose c a b => c.Pin ⊕ (a.Pin ⊕ b.Pin)

def Formula.net : (expression : Formula n) → expression.Pin → Fin n
  | .constant _, p => nomatch p
  | .read net _, _ => net
  | .word _ _ pins, i => (pins.get i).1
  | .not value, p => value.net p
  | .binary _ a _, .inl p => a.net p
  | .binary _ _ b, .inr p => b.net p
  | .choose c _ _, .inl p => c.net p
  | .choose _ a _, .inr (.inl p) => a.net p
  | .choose _ _ b, .inr (.inr p) => b.net p

def Formula.info : (expression : Formula n) → expression.Pin → PortInfo
  | .constant _, p => nomatch p
  | .read _ info, _ => info
  | .word _ _ pins, i => (pins.get i).2
  | .not value, p => value.info p
  | .binary _ a _, .inl p => a.info p
  | .binary _ _ b, .inr p => b.info p
  | .choose c _ _, .inl p => c.info p
  | .choose _ a _, .inr (.inl p) => a.info p
  | .choose _ _ b, .inr (.inr p) => b.info p

abbrev Formula.signature (expression : Formula n) : Interface := {
  Port := expression.Pin, Value := fun _ => Bool, info := expression.info }

def Formula.eval : (expression : Formula n) → expression.signature.Bundle → Bool
  | .constant value, _ => value
  | .read .., values => values ()
  | .word spec i pins, values => (spec.bit i ((List.finRange pins.length).map values)).getD false
  | .not a, values => !(a.eval values)
  | .binary op a b, values => op.apply (a.eval (fun p => values (.inl p)))
      (b.eval (fun p => values (.inr p)))
  | .choose c a b, values => if c.eval (fun p => values (.inl p)) then
      a.eval (fun p => values (.inr (.inl p))) else b.eval (fun p => values (.inr (.inr p)))

def Formula.dependencies : Formula n → List (Fin n)
  | .constant _ => []
  | .read net _ => [net]
  | .word _ _ pins => pins.map Prod.fst
  | .not a => a.dependencies
  | .binary _ a b => a.dependencies ++ b.dependencies
  | .choose c a b => c.dependencies ++ a.dependencies ++ b.dependencies

theorem Formula.net_mem (expression : Formula n) (pin : expression.Pin) :
    expression.net pin ∈ expression.dependencies := by
  induction expression with
  | constant => exact Empty.elim pin
  | read => exact List.mem_cons_self
  | word _ _ pins => exact List.mem_map_of_mem (List.get_mem pins pin)
  | not a ih => exact ih pin
  | binary op a b ha hb =>
    cases pin with
    | inl p => exact List.mem_append_left _ (ha p)
    | inr p => exact List.mem_append_right _ (hb p)
  | choose c a b hc ha hb =>
    cases pin with
    | inl p => exact List.mem_append_left _ (List.mem_append_left _ (hc p))
    | inr p => cases p with
      | inl p => exact List.mem_append_left _ (List.mem_append_right _ (ha p))
      | inr p => exact List.mem_append_right _ (hb p)

structure Assignment where
  target : Semantic.Expr
  mode : Semantic.Behavior.DelayMode
  transaction : Semantic.Behavior.Transaction
  delayFs : Rat
  deriving Repr, BEq, Inhabited

structure Gate (n : Nat) where
  process : ProcessId
  original : Semantic.Concurrent.Process
  info : ComponentInfo
  target : Fin n
  output : PortInfo
  expression : Formula n
  assignments : List Assignment

structure Binding (n : Nat) where
  net : Fin n
  info : PortInfo

structure Program where
  source : Semantic.Concurrent.CheckedDesign
  info : ComponentInfo
  nets : Array Net
  inputs : Array (Binding nets.size)
  outputs : Array (Binding nets.size)
  seeds : List (Fin nets.size × Bool)
  gates : List (Gate nets.size)

/-- Find the net that carries a particular elaborated scalar signal. -/
def Program.net? (program : Program) (leaf : Semantic.Concurrent.SignalLeaf) :
    Option (Fin program.nets.size) :=
  (List.finRange program.nets.size).find? (fun p =>
    program.nets[p].views.any (·.leaf == leaf))

/-- Look up a net by any of its hierarchical names, including port aliases. -/
def Program.named? (program : Program) (path : String) : Option (Fin program.nets.size) :=
  (List.finRange program.nets.size).find? (fun p => program.nets[p].views.any (·.info.path == path))

/-- Two leaves are connected when both lookups succeed and select the same net. -/
def Program.Connected (program : Program) (a b : Semantic.Concurrent.SignalLeaf) : Prop :=
  ∃ pin, program.net? a = some pin ∧ program.net? b = some pin

/-- Every elaborated port connection is represented by a shared net. -/
def Program.LinksSound (program : Program) : Prop :=
  ∀ c ∈ program.source.design.connections.toList, program.Connected c.formal c.actual

instance (p : Program) : Decidable p.LinksSound := by
  unfold Program.LinksSound Program.Connected
  infer_instance

/-- A gate cannot read its own target. Later gates must preserve both its target
and the nets it read, so all dependencies refer to earlier values. -/
def FutureSafe : List (Gate n) → Prop
  | [] => True
  | g :: rest =>
    g.target ∉ g.expression.dependencies ∧ (∀ later ∈ rest, later.target ≠ g.target ∧
      ∀ input ∈ g.expression.dependencies, later.target ≠ input) ∧ FutureSafe rest

/-- Check each gate against the remaining schedule, then check the tail. -/
instance decidableFutureSafe (gates : List (Gate n)) : Decidable (FutureSafe gates) :=
  match gates with
  | [] => isTrue trivial
  | g :: rest => by
    letI := decidableFutureSafe rest
    unfold FutureSafe
    infer_instance

/-- Check that each input is available before use, each net is written at most
once and every output has a value after the final gate. -/
def validate (program : Program) : Bool := Id.run do
  if program.nets.any (·.views.isEmpty) then return false
  let mut ready := program.inputs.toList.map (·.net) ++ program.seeds.map Prod.fst
  if ready.eraseDups.length != ready.length then return false
  for gate in program.gates do
    if ready.contains gate.target || !gate.expression.dependencies.all ready.contains then
      return false
    ready := gate.target :: ready
  return program.outputs.all (fun b => ready.contains b.net)

/-- Return the top-level input position supplying a given net, if any. -/
def Program.input? (p : Program) (net : Fin p.nets.size) : Option (Fin p.inputs.size) :=
  (List.finRange p.inputs.size).find? (fun i => p.inputs[i].net == net)

/-- Input bindings round-trip through their net identities. -/
def Program.InputLookup (p : Program) : Prop :=
  ∀ i : Fin p.inputs.size, p.input? p.inputs[i].net = some i

/-- No gate can overwrite a top-level input. -/
def Program.InputsReadOnly (p : Program) : Prop :=
  ∀ g ∈ p.gates, ∀ b ∈ p.inputs.toList, g.target ≠ b.net

instance (p : Program) : Decidable p.InputLookup := by
  unfold Program.InputLookup
  infer_instance

instance (p : Program) : Decidable p.InputsReadOnly := by
  unfold Program.InputsReadOnly
  infer_instance

/-- A program together with evidence of the routing and schedule checks. -/
structure Checked where
  program : Program
  valid : validate program = true
  links : program.LinksSound
  ordered : FutureSafe program.gates
  inputs : program.InputLookup
  readOnly : program.InputsReadOnly

end LeanVHDL.CircuitIR.Netlist
