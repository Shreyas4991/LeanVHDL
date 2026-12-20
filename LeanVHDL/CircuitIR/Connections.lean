/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.CircuitIR.Semantics

/-!
# Reasoning about circuit wiring

This module describes how wires route values between interfaces and proves that composing
two wirings gives the same result as applying them in sequence. A wire can select a source
port or supply a constant.

The connection lemmas let proofs follow a value through duplication, swapping, composition
and named components.
-/

namespace LeanVHDL.CircuitIR
open Timing

def Circuit.primitiveCount {P : Interface → Interface → Type 1} :
    {I O : Interface} → Circuit P I O → Nat
  | _, _, .wire _ => 0
  | _, _, .primitive _ => 1
  | _, _, .comp first second | _, _, .tensor first second =>
      first.primitiveCount + second.primitiveCount
  | _, _, .feedback _ _ body | _, _, .named _ body => body.primitiveCount

def Source.substitute {I M : Interface} (wiring : Wiring I M) :
    Source M A → Source I A
  | .port p => wiring.source p
  | .constant value => .constant value

def Wiring.comp {I M O : Interface} (first : Wiring I M) (second : Wiring M O) : Wiring I O :=
  ⟨fun p => (second.source p).substitute first⟩

@[simp] theorem Source.read_substitute {I M : Interface} (wiring : Wiring I M)
    (source : Source M A) (values : I.Bundle) :
    (source.substitute wiring).read values = source.read (wiring.apply values) := by
  cases source <;> rfl

@[simp] theorem Wiring.apply_comp {I M O : Interface} (first : Wiring I M)
    (second : Wiring M O) (values : I.Bundle) :
    (first.comp second).apply values = second.apply (first.apply values) := by
  funext p
  exact Source.read_substitute first (second.source p) values

@[simp] theorem Wiring.apply_duplicate (I : Interface) (values : I.Bundle) :
    (Wiring.duplicate I).apply values = Interface.join values values := by
  funext p
  cases p <;> rfl

@[simp] theorem Wiring.apply_swap {I J : Interface} (values : (I.tensor J).Bundle) :
    (Wiring.swap I J).apply values =
      Interface.join (Interface.right values) (Interface.left values) := by
  funext p
  cases p <;> rfl

@[simp] theorem Interface.join_projections {I J : Interface} (values : (I.tensor J).Bundle) :
    Interface.join (Interface.left values) (Interface.right values) = values := by
  funext p
  cases p <;> rfl

@[simp] theorem Circuit.denote_wire_iff {P : Interface → Interface → Type 1}
    (model : PrimitiveModel P) {I O : Interface} (wiring : Wiring I O)
    (x : History I.Bundle) (y : History O.Bundle) :
    (Circuit.wire wiring : Circuit P I O).denote model x y ↔
      y = History.map wiring.apply x := Iff.rfl

@[simp] theorem Circuit.denote_comp_iff {P : Interface → Interface → Type 1}
    (model : PrimitiveModel P) {I M O : Interface} (first : Circuit P I M)
    (second : Circuit P M O) (x : History I.Bundle) (y : History O.Bundle) :
    (first.comp second).denote model x y ↔
      ∃ middle, first.denote model x middle ∧ second.denote model middle y := Iff.rfl

@[simp] theorem Circuit.denote_named {P : Interface → Interface → Type 1}
    (model : PrimitiveModel P) {I O : Interface} (info : ComponentInfo) (body : Circuit P I O) :
    (Circuit.named info body).denote model = body.denote model := rfl

theorem Wiring.connected {I O : Interface} (wiring : Wiring I O)
    (input : I.Port) (output : O.Port) (sameType : O.Value output = I.Value input)
    (connection : sameType ▸ wiring.source output = Source.port input)
    (x : I.Bundle) : sameType ▸ wiring.apply x output = x input := by
  have transport (A B : Type) (h : A = B) (source : Source I A) :
      h ▸ source.read x = (h ▸ source).read x := by
    cases h
    rfl
  exact (transport _ _ sameType (wiring.source output)).trans
    (congrArg (fun source => source.read x) connection)

end LeanVHDL.CircuitIR
