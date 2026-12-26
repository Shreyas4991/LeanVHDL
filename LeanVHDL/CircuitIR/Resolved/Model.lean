/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Basic
import LeanVHDL.Standard.StdLogic1164

/-!
# Signals and drivers in a resolved circuit

Each scalar net has one equation. Independent sources within that equation
retain their identities, including registers that happen to drive the same
bus. A bidirectional terminal accepts a contribution from the environment
and exposes the resolved value. Expressions refer only to finite net indices.
The graph contains no evaluation order or timing policy.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore

/-- Logical operations on a single IEEE lane. -/
inductive Op where
  | and | or | xor
  deriving Repr, BEq, DecidableEq

/-- A combinational data path. A selection tests exact VHDL equality
with its literal. Releasing a line is an ordinary literal Z. -/
inductive Term (n : Nat) where
  | literal (value : Logic)
  | read (net : Fin n)
  | inv (arg : Term n)
  | binary (op : Op) (left right : Term n)
  | select (test : Term n) (level : Logic) (yes no : Term n)
  deriving Repr, DecidableEq

/-- Net operands, retaining repeated occurrences and their order. -/
def Term.reads : Term n → List (Fin n)
  | .literal _ => []
  | .read i => [i]
  | .inv x => x.reads
  | .binary _ a b => a.reads ++ b.reads
  | .select c _ a b => c.reads ++ a.reads ++ b.reads

/-- Detect an explicit release in a driver's output alternatives. -/
def Term.releases : Term n → Bool
  | .literal .z => true
  | .select _ _ a b => a.releases || b.releases
  | _ => false

/-- A driver identity is local to its target signal. A child contributes
its own driving value to the parent, including when it reads back the bus. -/
inductive SourceId (n : Nat) where
  | process (index : Nat)
  | port (child : Fin n)
  | tie
  deriving Repr, DecidableEq

/-- Storage breaks the instantaneous dependency on the data expression. -/
structure Register (n : Nat) where
  /-- Input carrying the clock. -/
  clock : Fin n
  /-- True for rising edges, false for falling edges. -/
  rising : Bool
  /-- Initial contribution before the first active edge. -/
  initial : Logic
  deriving Repr

/-- One independent contribution to a scalar signal. -/
structure Driver (n : Nat) where
  /-- Identity retained across changes to the driven value. -/
  id : SourceId n
  /-- Combinational value or data input of the register. -/
  data : Term n
  /-- Optional sampling rule and initial state. -/
  register : Option (Register n) := none
  /-- Source site for diagnostics and later interpretation. -/
  origin : Origin := {}
  deriving Repr

/-- Unresolved signals have exactly one source by construction. A pad
has a distinct optional external contribution in addition to its drivers. -/
inductive Equation (n : Nat) where
  | input
  | single (driver : Driver n)
  | resolved (drivers : List (Driver n))
  | pad (drivers : List (Driver n))
  deriving Repr

/-- Contributions supplied by the circuit, excluding the environment. -/
def Equation.drivers : Equation n → List (Driver n)
  | .input => []
  | .single d => [d]
  | .resolved ds | .pad ds => ds

/-- Combinational dependencies alone constrain the settling order. -/
def Driver.reads (driver : Driver n) : List (Fin n) :=
  if driver.register.isSome then [] else driver.data.reads

/-- Wires that must settle before this net can be evaluated. -/
def Equation.reads (e : Equation n) : List (Fin n) :=
  e.drivers.flatMap Driver.reads

/-- A finite family of simultaneous signal equations. -/
abbrev Graph (n : Nat) := Fin n → Equation n

/-- Interpretation of a value at each scalar net. -/
abbrev Values (n : Nat) (V : Type) := Fin n → V

/-- A separate storage slot per driver, even on a shared net. -/
abbrev State (n : Nat) (V : Type) := Fin n → SourceId n → V

/-- Boundary conditions for a single observation. -/
structure Environment (n : Nat) (V : Type) where
  /-- Ordinary input levels. Only input equations inspect this field. -/
  input : Values n V
  /-- Optional contribution on each external bidirectional terminal. -/
  external : Fin n → Option V := fun _ => none

end LeanVHDL.CircuitIR.Resolved
