/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Behavior.Analyze
import LeanVHDL.ResolvedCore.Semantic.FileStore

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
driving value, inward conversion to the effective value of the actual signal.
For same-type bidirectional ports, a bare name denotes an unconverted path. -/
structure PortConversion where
  /-- Conversion of the child's driving value, absent for an input port. -/
  outward : Option Expr := none
  /-- Conversion of the actual's effective value, absent for an output port. -/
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
  /-- Alternate specializations keyed by their component configuration site. -/
  configured : List (Origin × SpecializedBinding) := []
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
  /-- External names borrow storage from this or another elaborated region. -/
  externalObjects : List (DeclId × ObjectId) := []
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

/-- A view of a signal, retaining the bounds of the selected name. -/
structure Selected where
  /-- Subtype of the view, including the range of a slice. -/
  subtype : SubtypeInstance
  /-- Scalar destinations in the view's left-to-right order. -/
  leaves : List SignalLeaf
  deriving Repr, BEq, Inhabited

/-- A port conversion consumes and produces values of the selected
subtypes before mapping them to individual scalar routes. -/
structure ConvertedConnection where
  /-- Port object in the child instance. -/
  formal : ObjectId
  /-- Formal name used to reconstruct the selection during validation. -/
  formalName : Expr
  /-- Part of the child port covered by this association, including null slices. -/
  formalView : Selected
  /-- Actual name in the caller, used to validate the elaborated selection. -/
  actualName : Expr
  /-- Signal object in the enclosing instance. -/
  actual : ObjectId
  /-- Selected actual leaves and their bounds, in VHDL element order. -/
  selection : Selected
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
  /-- File inputs available at elaboration. When omitted the simulator
  initializes the file objects once the caller supplies the records. -/
  fileInputs : Option FileInputs := none
  /-- Maximum TEXTIO characters per record, including field padding. -/
  maxLineLength : Nat := 1048576
  /-- Suppress hierarchical names when evaluating protected source. -/
  redactPaths : Bool := false
  /-- Disallowed pairs of external-name proxy and target declarations.
  Checked as each instance binds, before a reference can enter an initializer. -/
  deniedBindings : List (DeclId × DeclId) := []
  deriving Repr, BEq, Inhabited

structure Top where
  library : String := "work"
  entity : String
  architecture : Option String := none
  generics : List (String × Value) := []
  deriving Repr, Inhabited

/-- A report or failed assertion from an initializer or a resolution
function. These evaluations have a hierarchy path but no driving process. -/
structure EvaluationNotice where
  /-- False for an unconditional report and true for a failed assertion. -/
  assertion : Bool
  /-- The evaluated report expression, if specified. -/
  text : Option Value
  /-- The explicit SEVERITY_LEVEL, if supplied. -/
  severity : Option Value
  /-- Source span of the assertion or report statement. -/
  origin : Origin
  /-- File effects through this notice, for runs that stop at its severity. -/
  files : Option FileStore := none
  deriving Repr

/-- All observable effects through a severity stop during elaboration.
An interrupted hierarchy never becomes a checked design. -/
structure InitializationStop where
  /-- Ordered reports with their elaboration paths, including the stopping report. -/
  notices : Array (String × EvaluationNotice)
  /-- External state at the point where initialization ended. -/
  files : Option FileStore

/-- Keep a requested severity stop distinct from an elaboration error. -/
abbrev Initializing := ExceptT InitializationStop Result

/-- Callers building a reusable design or previewing a value set no cutoff. -/
def Initializing.complete (action : Initializing α) : Result α := do
  let .ok result ← action.run | errorAt {} .invalidCore "unexpected initialization stop without a cutoff"
  return result

/-- An allocated variable or private field retains its concrete bounds. -/
structure DesignatedVariable where
  /-- Subtype specialized in the allocating call frame. -/
  subtype : SubtypeInstance
  /-- Current contents, shared by every live alias of this variable. -/
  value : Value
  deriving Repr, Inhabited

/-- Addresses are never reused during a run. A released cell becomes
empty, so an old alias cannot refer to a more recent allocation. -/
abbrev EvaluationHeap := Array (Option DesignatedVariable)

/-- A protected object is identified by its elaborated root and the
private declarations followed to reach it. Siblings may share a type. -/
structure Receiver where
  /-- Index in the elaborated design's object array. -/
  root : Nat
  /-- Private declaration indices, innermost first for constant-time extension. -/
  path : List Nat := []
  deriving Repr, BEq, Hashable, Inhabited

/-- Descend through the given protected variable in a private body. -/
def Receiver.child (parent : Receiver) (id : DeclId) : Receiver :=
  {parent with path := id.index :: parent.path}

/-- Each receiver owns a distinct set of fields. Nested receivers have
their own entries so a call can immediately update just its own fields. -/
abbrev ProtectedStorage := Std.HashMap Receiver (List (DeclId × DesignatedVariable))

/-- The path to a private file consists of its receiver path followed
by its own declaration. The connection survives a close and reopen. -/
abbrev PrivateFiles := Std.HashMap Receiver Nat

/-- Reserve 0 and 1 for the standard streams. Even keys above them
identify design objects. Odd keys are reserved for private files, whose
number is independent of the final number of design objects. -/
def objectHandle (index : Nat) : Nat := 2 * index + 2

/-- Assign a stable identity to a file inside a protected object. -/
def privateHandle (index : Nat) : Nat := objectHandle index + 1

structure Design where
  program : Program
  top : Top
  limits : Limits
  root : InstanceId
  /-- Concrete bounds of named subtypes, evaluated once per declaring instance. -/
  subtypeBounds : Std.HashMap (Nat × Nat) SubtypeInstance := {}
  /-- Messages from evaluated object defaults in declaration order. -/
  initialNotices : Array (String × EvaluationNotice) := #[]
  /-- Private fields after initialization, before process activation. -/
  initialMembers : ProtectedStorage := {}
  /-- Access values in private fields retain these addresses at time zero. -/
  initialHeap : EvaluationHeap := #[]
  /-- Open connections and external records after declaration evaluation. -/
  initialFiles : Option FileStore := none
  /-- Connection identities of files owned by shared protected receivers. -/
  privateFiles : PrivateFiles := {}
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
