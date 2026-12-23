/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Behavior.Analyze

/-!
# Concurrent templates and elaborated instances

The concurrent model represents a design at two stages. `Program` contains reusable source
regions, instance templates and configuration rules. `Design` records the hierarchy produced
for one top, including specialized types and objects.

A `SignalLeaf` identifies a scalar part of an object. Connections and drivers use these
identities to distinguish individual elements of arrays and fields of records.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

inductive Actual where
  | expression (value : Expr)
  | default_ (value : Expr)
  | open_
  deriving Repr, BEq, Inhabited

/-- The two directions of a port conversion. Outward conversion applies to the
driving value, inward conversion to the effective value of the actual signal. -/
structure PortConversion where
  /-- Expression over the formal port in the child's interface. -/
  outward : Expr
  /-- Reverse conversion, required for bidirectional ports. -/
  inward : Option Expr := none
  deriving Repr, BEq, Inhabited

structure Association where
  /-- A formal conversion connects signals whose types or leaf counts can differ. -/
  conversion : Option PortConversion := none
  formal : DeclId
  /-- A selected subelement/slice, or the whole interface object. -/
  selection : Expr
  actual : Actual
  inertial : Bool := false
  wasOpen : Bool := false
  origin : Origin
  deriving Repr, BEq, Inhabited

inductive Target where
  | entity (declaration : DeclId) (architecture : Option DeclId)
  | component (declaration : DeclId)
  | configuration (declaration : DeclId)
  deriving Repr, BEq, Inhabited

/-- A concrete component-to-entity binding. Maps use the private declaration
identities of this instantiation and preserve omitted maps for default binding. -/
structure SpecializedBinding where
  /-- Component with the actual types bound. -/
  component : DeclId
  /-- Original entity required by this specialization. -/
  original : DeclId
  /-- Entity checked against that component. -/
  entity : DeclId
  /-- Object associations supplied by the binding indication. -/
  generics : Option (List Association) := none
  /-- Explicit port remapping between the two private interfaces. -/
  ports : Option (List Association) := none
  deriving Repr, BEq, Inhabited

structure InstanceTemplate where
  target : Target
  /-- Concrete component and entity interfaces. Configuration rules still
  identify the original declaration, shared by all its instances. -/
  specialized : Option SpecializedBinding := none
  generics : List Association
  ports : List Association
  deriving Repr, BEq, Inhabited

structure GenerateAlternative where
  scope : ScopeId
  condition : Option Expr := none
  choices : List Choice := []
  deriving Repr, BEq, Inhabited

inductive Node where
  | process_ (scope : ScopeId)
  | equivalent (statement : Behavior.Statement) (postponed : Bool) (guard : Option DeclId)
  | instance (template : InstanceTemplate)
  | block_ (scope : ScopeId) (generics ports : List Association) (guard : Option (DeclId × Expr))
  | forGenerate (scope : ScopeId) (parameter : DeclId) (range : DiscreteRange)
  | ifGenerate (alternatives : List GenerateAlternative)
  | caseGenerate (selector : Expr) (alternatives : List GenerateAlternative)
  deriving Repr, BEq, Inhabited

structure Statement where
  label : Option DeclId
  origin : Origin
  node : Node
  deriving Repr, BEq, Inhabited

structure Region where
  scope : ScopeId
  statements : List Statement
  deriving Repr, BEq, Inhabited

inductive InstantiationSelection where
  | all | others | labels (declarations : List DeclId)
  deriving Repr, BEq, Inhabited

structure BlockSelection where
  scope : ScopeId
  choice : Option Choice := none
  origin : Origin
  deriving Repr, BEq, Inhabited

structure ConfiguredBlock where
  path : List BlockSelection
  ancestors : List (ScopeId × DeclId × InstantiationSelection) := []
  deriving Repr, BEq, Inhabited

structure BindingRule where
  scope : ScopeId
  component : DeclId
  selection : InstantiationSelection
  target : Option Target
  explicitOpen : Bool := false
  incremental : Bool := false
  ancestors : List (ScopeId × DeclId × InstantiationSelection) := []
  blocks : List BlockSelection := []
  generics : Option (List Association) := none
  ports : Option (List Association) := none
  origin : Origin
  deriving Repr, BEq, Inhabited

structure Configuration where
  declaration : DeclId
  entity : DeclId
  architecture : DeclId
  rules : List BindingRule
  blocks : List ConfiguredBlock := []
  deriving Repr, BEq, Inhabited

/-- A disconnection specification before generic constants and object bounds
are available. A wildcard has already been expanded to local declarations. -/
structure Disconnection where
  /-- Declarative part that owns the guarded signals. -/
  scope : ScopeId
  /-- Whole signals or locally static selections in source order. -/
  targets : List Expr
  /-- Static TIME expression evaluated separately in each instance. -/
  delay : Expr
  /-- OTHERS leaves previously covered signals alone. -/
  others : Bool
  deriving Repr, Inhabited

structure Program where
  behavior : Behavior.Program
  regions : Array Region
  /-- Disconnection specifications in declaration order. -/
  disconnections : Array Disconnection := #[]
  bindingRules : List BindingRule := []
  configurations : Array Configuration := #[]
  deriving Repr, Inhabited

/-- A source type declared in an instantiated region acquires a fresh nominal
identity in each elaboration of that region. Package/prelude types remain global. -/
structure TypeIdentity where
  template : TypeId
  owner : Option InstanceId := none
  deriving Repr, BEq, Inhabited

structure Bounds where
  left : Value
  right : Value
  direction : Direction
  deriving Repr, BEq, Inhabited

def Bounds.length (bounds : Bounds) : Option Nat := do
  let a ← rank? bounds.left
  let b ← rank? bounds.right
  return (if bounds.direction == .to then b-a+1 else a-b+1).toNat

structure SubtypeInstance where
  template : SubtypeId
  type : TypeIdentity
  scalarRange : Option Bounds := none
  indices : List Bounds := []
  /-- Array element or record fields, in declaration order. Access designated
  subtypes are not recursively expanded at elaboration. -/
  components : List SubtypeInstance := []
  resolved : Bool := false
  deriving Repr, BEq
instance : Inhabited SubtypeInstance := ⟨{template := ⟨0⟩, type := {template := ⟨0⟩}}⟩

structure BoundExpr where
  owner : InstanceId
  expression : Expr
  deriving Repr, BEq, Inhabited

structure SourceRef where
  scope : ScopeId
  position : Nat
  deriving Repr, BEq, Inhabited

/-- The hierarchy records both elaborated regions and inert unbound statements. -/
inductive InstanceKind where
  /-- The selected entity declaration and architecture body. -/
  | entity (entity architecture : DeclId)
  /-- An elaborated component interface enclosing one bound design entity. -/
  | component (declaration : DeclId)
  | block_ | generate | process_
  /-- Source marker only. No interface objects, processes or child instances exist. -/
  | unbound (component : DeclId)
  deriving Repr, BEq, Inhabited

structure Instance where
  kind : InstanceKind
  parent : Option InstanceId
  /-- Entity instances start a fresh lexical environment; structural children
  retain theirs. Port actuals explicitly reference the caller's environment. -/
  lexicalParent : Option InstanceId
  scopes : List ScopeId
  /-- Packages declared locally, whose types depend on this instance. -/
  packages : List (ScopeId × String) := []
  /-- Library packages have global type identities. Their signals use
  storage in the root without becoming local to its entity. -/
  libraryPackages : List (ScopeId × String) := []
  path : String
  source : Option SourceRef := none
  configuration : Option DeclId := none
  generateValue : Option Value := none
  guard : Option (DeclId × Expr) := none
  objects : List ObjectId := []
  children : List InstanceId := []
  deriving Repr, BEq, Inhabited

/-- Include the package path in signal names shared by waveform and netlist clients. -/
def Instance.objectPath (inst : Instance) (decl : Names.Declaration) : String :=
  let path := (inst.packages.lookup decl.scope).orElse fun _ => inst.libraryPackages.lookup decl.scope
  path.getD inst.path ++ "." ++ decl.name.spelling

structure Object where
  declaration : DeclId
  owner : InstanceId
  subtype : SubtypeInstance
  class_ : ObjectClass
  initial : Option Value
  /-- Input expressions are connections, not aliases to their denoted root. -/
  actual : Option BoundExpr := none
  deriving Repr, BEq, Inhabited

structure SignalLeaf where
  object : ObjectId
  /-- Array ordinal positions and record field positions, recursively. -/
  path : List Nat := []
  deriving Repr, BEq, Inhabited

/-- A whole port and its actual are converted together before scalar routing. -/
structure ConvertedConnection where
  /-- Port object in the child instance. -/
  formal : ObjectId
  /-- Signal object in the enclosing instance. -/
  actual : ObjectId
  /-- The conversion functions are visible in this caller. -/
  caller : InstanceId
  /-- Checked conversions at the association. -/
  conversion : PortConversion
  deriving Repr, BEq, Inhabited

structure Connection where
  formal : SignalLeaf
  actual : SignalLeaf
  deriving Repr, BEq, Inhabited

inductive ProcessCode where
  | body (scope : ScopeId)
  | equivalent (statement : Behavior.Statement) (guard : Option DeclId)
  | association (target : ObjectId) (selection : Expr) (actual : BoundExpr)
  deriving Repr, BEq, Inhabited

structure Process where
  owner : InstanceId
  /-- Full label or generated path for reporting a concurrent statement.
  Explicit processes use their own instance path. -/
  statementPath : Option String := none
  /-- Declaration of a labeled concurrent statement lowered to an implicit
  process. Explicit processes carry their labels on the enclosing instance. -/
  statementLabel : Option DeclId := none
  code : ProcessCode
  postponed : Bool
  sensitivity : Behavior.Sensitivity
  deriving Repr, BEq, Inhabited

structure Driver where
  process : ProcessId
  target : SignalLeaf
  deriving Repr, BEq, Inhabited

structure Limits where
  maxInstances : Nat := 10000
  maxLeaves : Nat := 100000
  maxDepth : Nat := 256
  evaluationFuel : Nat := 100000
  /-- Maximum nesting of functions evaluated during elaboration. -/
  maxFunctionDepth : Nat := 64
  deriving Repr, BEq, Inhabited

structure Top where
  library : String := "work"
  entity : String
  architecture : Option String := none
  generics : List (String × Value) := []
  deriving Repr, Inhabited

structure Design where
  program : Program
  top : Top
  limits : Limits
  root : InstanceId
  instances : Array Instance := #[]
  objects : Array Object := #[]
  processes : Array Process := #[]
  drivers : Array Driver := #[]
  /-- Explicit delays in femtoseconds by scalar signal. Missing entries mean zero. -/
  disconnectDelays : Std.HashMap (Nat × List Nat) Nat := {}
  connections : Array Connection := #[]
  /-- Whole-port conversions may change the number of scalar leaves. -/
  converted : Array ConvertedConnection := #[]
  deriving Repr, Inhabited

end LeanVHDL.ResolvedCore.Semantic.Concurrent
