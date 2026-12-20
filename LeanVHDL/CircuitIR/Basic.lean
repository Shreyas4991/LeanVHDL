/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.Timing.Delay
import LeanVHDL.ResolvedCore.Semantic.Concurrent.Model

/-!
# Circuit syntax and typed ports

The circuit language describes how primitives, wires and delayed feedback connect typed
input and output interfaces. Circuits can be composed in series or placed in parallel, and a
named component can retain its original VHDL declarations.

Each port has its own value type. Wiring uses port identities, so identical names in
different instances do not create a connection.
-/

namespace LeanVHDL.CircuitIR
open ResolvedCore

structure PortInfo where
  name : String
  typeName : String
  mode : PortMode
  path : String := ""
  origin : Origin := {}
  /-- The whole source object; composite ports are not silently scalarized. -/
  source : Option ObjectId := none
  /-- Scalar ordinal selection within the source object, when flattened. -/
  selection : List Nat := []
  subtype : Option Semantic.Concurrent.SubtypeInstance := none
  deriving Repr, BEq, Inhabited

/-- Full resolved object/declaration records retain generic values, initializers,
defaults, modes, subtypes and actual associations without serializing to strings. -/
structure ObjectInfo where
  id : ObjectId
  declaration : Names.Declaration
  binding : Semantic.Object
  object : Semantic.Concurrent.Object

structure ComponentInfo where
  label : String
  path : String
  entity : String := ""
  architecture : String := ""
  origin : Origin := {}
  source : Option (InstanceId × Semantic.Concurrent.Instance) := none
  objects : Array ObjectInfo := #[]

structure Interface where
  Port : Type
  Value : Port → Type
  info : Port → PortInfo

abbrev Interface.Bundle (signature : Interface) := (port : signature.Port) → signature.Value port

abbrev Interface.singleton (A : Type) (port : PortInfo) : Interface where
  Port := Unit
  Value := fun _ => A
  info := fun _ => port

abbrev Interface.tensor (first second : Interface) : Interface where
  Port := first.Port ⊕ second.Port
  Value := Sum.elim first.Value second.Value
  info := Sum.elim first.info second.info

abbrev Interface.unit : Interface where
  Port := Empty
  Value := Empty.elim
  info := Empty.elim

def Interface.left {first second : Interface} (values : (first.tensor second).Bundle) :
    first.Bundle :=
  fun port => values (.inl port)
def Interface.right {first second : Interface} (values : (first.tensor second).Bundle) :
    second.Bundle :=
  fun port => values (.inr port)
def Interface.join {first second : Interface} (a : first.Bundle) (b : second.Bundle) :
    (first.tensor second).Bundle := fun port => match port with | .inl p => a p | .inr p => b p

@[simp] theorem Interface.left_join {first second : Interface}
    (a : first.Bundle) (b : second.Bundle) :
    Interface.left (Interface.join a b) = a := rfl
@[simp] theorem Interface.right_join {first second : Interface}
    (a : first.Bundle) (b : second.Bundle) :
    Interface.right (Interface.join a b) = b := rfl

/-- Structural wiring selects an input port or a constant. It cannot hide a
Boolean/analog operation inside a purported zero-delay wire. -/
inductive Source (input : Interface) : Type → Type 1 where
  | port (id : input.Port) : Source input (input.Value id)
  | constant (value : A) : Source input A

structure Wiring (input output : Interface) where
  source : (port : output.Port) → Source input (output.Value port)

def Source.read {input : Interface} (source : Source input A) (values : input.Bundle) : A :=
  match source with | .port p => values p | .constant value => value

def Wiring.apply {input output : Interface} (wiring : Wiring input output)
    (values : input.Bundle) : output.Bundle :=
  fun port => (wiring.source port).read values

def Wiring.identity (signature : Interface) : Wiring signature signature := ⟨Source.port⟩
def Wiring.duplicate (signature : Interface) : Wiring signature (signature.tensor signature) :=
  ⟨fun port => match port with | .inl p => .port p | .inr p => .port p⟩
def Wiring.swap (first second : Interface) : Wiring (first.tensor second) (second.tensor first) :=
  ⟨fun port => match port with
    | .inl p => Source.port (input := first.tensor second) (Sum.inr p)
    | .inr p => Source.port (input := first.tensor second) (Sum.inl p)⟩
def Wiring.discard (signature : Interface) : Wiring signature Interface.unit :=
  ⟨fun port => nomatch port⟩

/-- Typed structural circuit descriptions, interpreted separately by `Circuit.denote`.

The inductive structure follows the gate/plug/serial/parallel/loop vocabulary of:

* João Paulo Pizani Flor, Wouter Swierstra and Yorick Sijsling,
  [*Pi-Ware: Hardware Description and Verification in Agda*](https://doi.org/10.4230/LIPIcs.TYPES.2015.9),
  TYPES 2015, proceedings published 2018, §3 (Listing 2).
* Thomas Braibant, [*Coquet: a Coq library for verifying hardware*](https://arxiv.org/abs/1108.4253),
  CPP 2011, §2.4–2.5 (Figures 3–4): typed circuit syntax and relational interpretation.

Serial and parallel composition also follow the arrow/category perspective of:

* Ross Paterson, [*Arrows and computation*](https://www.cs.ox.ac.uk/publications/books/fop/),
  chapter 10 of *The Fun of Programming*, 2003, pp. 201–222.
* Conal Elliott, [*Compiling to categories*](https://conal.net/papers/compiling-to-categories/),
  ICFP 2017: interpreting a shared compositional vocabulary in different categories.
* Conal Elliott, [*Timely Computation*](https://conal.net/papers/timely-computation/),
  ICFP 2023, especially §14: inductive categorical syntax, alongside compositional
  specifications, implementations and timing proofs.

This IR adds named, heterogeneously typed interfaces and source metadata.
`wire` permits only structural selection/constants; computations belong in primitives.
`feedback` explicitly carries an initialized positive delay, rather than claiming
arbitrary relational loops have solutions. These choices are our adaptation, not
an implementation of all the constructions or results in those papers.
See `CircleanN/CircuitIR/README.md` for the constructor correspondence and bibliography. -/
inductive Circuit (Primitive : Interface → Interface → Type 1) :
    Interface → Interface → Type 2 where
  | wire {I O} (wiring : Wiring I O) : Circuit Primitive I O
  | primitive {I O} (cell : Primitive I O) : Circuit Primitive I O
  | comp {I M O} (first : Circuit Primitive I M) (second : Circuit Primitive M O) :
      Circuit Primitive I O
  | tensor {I J O P} (first : Circuit Primitive I O) (second : Circuit Primitive J P) :
      Circuit Primitive (I.tensor J) (O.tensor P)
  | feedback {I O S} (initial : Timing.History S.Bundle) (delay : Timing.PositiveDelay)
      (body : Circuit Primitive (I.tensor S) (O.tensor S)) : Circuit Primitive I O
  | named {I O} (info : ComponentInfo) (body : Circuit Primitive I O) : Circuit Primitive I O

end LeanVHDL.CircuitIR
