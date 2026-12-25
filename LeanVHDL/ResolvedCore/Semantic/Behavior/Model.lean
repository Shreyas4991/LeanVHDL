/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Model

/-!
# Sequential statements and process bodies

`Behavior.Program` extends a typed library with the bodies of processes and subprograms. Its
statement trees represent branches, loops, assignments, calls, waits and assertions.

A signal assignment records its delay mode and the transactions in its waveform. Each
transaction keeps its value and delay expressions for evaluation in the appropriate
instance.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Behavior

inductive Sensitivity where
  | absent | all | explicit (signals : List Expr)
  deriving Repr, BEq, Inhabited

inductive DelayMode where
  | transport | inertial (rejection : Option Expr)
  deriving Repr, BEq, Inhabited

structure Transaction where
  /-- `none` is a disconnection transaction (`null`), not a default signal value. -/
  value : Option Expr
  after : Option Expr := none
  deriving Repr, BEq, Inhabited

inductive Waveform where
  | unaffected | transactions (elements : List Transaction)
  deriving Repr, BEq, Inhabited

inductive LoopScheme where
  | forever | while_ (condition : Expr)
  | for_ (parameter : DeclId) (range : DiscreteRange)
  deriving Repr, BEq, Inhabited

mutual
structure Statement where
  label : Option DeclId := none
  origin : Origin := {}
  node : StatementNode
  /-- Object selected by a protected procedure call. -/
  receiver : Option DeclId := none
  deriving Repr, BEq

inductive StatementNode where
  | null_
  | assignVariable (target value : Expr)
  | assignSignal (target : Expr) (mode : DelayMode) (waveform : Waveform)
  | force (target : Expr) (mode : Option PortMode) (value : Expr)
  | release (target : Expr) (mode : Option PortMode)
  | branch (condition : Expr) (yes no : List Statement)
  /-- CASE and selected assignments share coverage and predefined matching rules. -/
  | case_ (matching : Bool) (selector : Expr) (alternatives : List Alternative)
  | loop_ (scope : ScopeId) (scheme : LoopScheme) (body : List Statement)
  | next_ (loop : ScopeId) (condition : Option Expr)
  | exit_ (loop : ScopeId) (condition : Option Expr)
  | return_ (value : Option Expr)
  | wait (signals : List Expr) (condition timeout : Option Expr)
  | assert_ (condition : Expr) (message severity : Option Expr)
  | report (message : Expr) (severity : Option Expr)
  | call (procedure : DeclId) (arguments : List Expr)
  deriving Repr, BEq

structure Alternative where
  choices : List Choice
  statements : List Statement
  deriving Repr, BEq
end

instance : Inhabited Statement := ⟨{node := .null_}⟩
instance : Inhabited Alternative := ⟨{choices := [], statements := []}⟩

inductive Owner where
  | process_ (postponed : Bool) (sensitivity : Sensitivity)
  | subprogram (declaration : DeclId)
  deriving Repr, BEq, Inhabited

structure Body where
  scope : ScopeId
  owner : Owner
  statements : List Statement
  origin : Origin
  deriving Repr, BEq, Inhabited

structure Program where
  library : Library
  bodies : Array Body
  /-- Concurrent regions await concurrent analysis and hierarchy elaboration. -/
  pendingConcurrent : List ScopeId
  deriving Repr, Inhabited

/-- Resolve a subprogram specification or its completion to the same body.
The formal declaration IDs in the body govern parameter bindings at a call. -/
def Program.bodyFor? (program : Program) (id : DeclId) : Option Body :=
  let declarations := program.library.names.declarations
  let original := (declarations[id.index]?).bind (·.completionOf) |>.getD id
  program.bodies.find? fun body => match body.owner with
    | .subprogram owner =>
      owner == original || (declarations[owner.index]?).any (·.completionOf == some original)
    | _ => false

end LeanVHDL.ResolvedCore.Semantic.Behavior
