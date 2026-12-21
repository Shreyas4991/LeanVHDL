/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Model

/-!
# Port metadata and structural wiring

A netlist retains the input and output types of each component and the original
declarations behind its ports. A wire selects a port or supplies a constant.
Wiring uses port identities, so identical names in different instances do not
create a connection.
-/

namespace LeanVHDL.CircuitIR
open ResolvedCore

/-- A port or selected leaf with its original VHDL declaration and subtype. -/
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

/-- Source identity of one component in the elaborated hierarchy. -/
structure ComponentInfo where
  label : String
  path : String
  entity : String := ""
  architecture : String := ""
  origin : Origin := {}
  source : Option (InstanceId × Semantic.Concurrent.Instance) := none
  objects : Array ObjectInfo := #[]

/-- An indexed family of typed ports together with their source metadata. -/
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

/-- Supply each output from an input of the same type or from a constant. -/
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

end LeanVHDL.CircuitIR
