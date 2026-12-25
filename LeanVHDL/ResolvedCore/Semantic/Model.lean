/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Index
import LeanVHDL.Standard.Types

/-!
# Typed declarations and expressions

The source library describes nominal types, constrained subtypes, objects and callable
profiles. Typed expressions retain source locations, staticness, selected overloads and any
subtype checks that remain to be performed.

An expression refers to a declaration by its source identifier. Elaboration can therefore
use the same expression in instances with different generic values and bounds.
-/

namespace LeanVHDL.ResolvedCore.Semantic

inductive Staticness where
  | local | global | dynamic
  deriving Repr, BEq, Inhabited

def Staticness.join (a b : Staticness) : Staticness :=
  if a == .dynamic || b == .dynamic then .dynamic
  else if a == .global || b == .global then .global else .local

inductive Value where
  | number (value : Rat)
  | enumeration (position : Nat)
  | array (elements : List Value)
  | record (fields : List Value)
  /-- Identity of a designated variable in the current simulation. -/
  | pointer (address : Nat)
  | null_
  deriving Repr, BEq, Inhabited

inductive Callee where
  | declaration (id : DeclId)
  | primitive (operator : String)
  deriving Repr, BEq, Inhabited

mutual
structure Expr where
  type : TypeId
  subtype : Option SubtypeId := none
  term : Term
  /-- Object selected by a protected function call. -/
  receiver : Option DeclId := none
  /-- Caller-selected function or type mark on an output formal. The term
  retains the inward expression, including any inverse conversion. -/
  copyOut : Option DeclId := none
  staticness : Staticness := .dynamic
  origin : Origin := {}
  deriving Repr, BEq

inductive Term where
  | literal (value : Value)
  | reference (declaration : DeclId)
  /-- PATH_NAME or INSTANCE_NAME evaluated in the enclosing hierarchy. -/
  | nameOf (target : DeclId) (includeArchitecture : Bool)
  | call (callee : Callee) (arguments : List Expr)
  | dereference (access : Expr)
  | field (record : Expr) (declaration : DeclId)
  | index (array : Expr) (indices : List Expr)
  | slice (array : Expr) (range : DiscreteRange)
  | aggregate (items : List AggregateItem)
  /-- An alias relabels array positions without allocating another object. -/
  | arrayView (subtype : SubtypeId) (source : Expr)
  | checkSubtype (subtype : SubtypeId) (value : Expr)
  | qualify (subtype : SubtypeId) (value : Expr)
  | convert (target : TypeId) (value : Expr)
  | attribute_ (base : AttributePrefix) (name : String) (arguments : List Expr)
  | allocate (subtype : SubtypeId) (initial : Option Expr)
  deriving Repr, BEq

structure DiscreteRange where
  left : Expr
  right : Expr
  direction : Direction
  /-- RANGE on an unconstrained formal inherits the actual direction.
  A REVERSE_RANGE reverses that direction. -/
  directionOf : Option DeclId := none
  /-- Open ports and designated arrays supply their direction through an attribute. -/
  ascending : Option Expr := none
  /-- Zero-based dimension supplying the direction of a formal's range. -/
  dimension : Nat := 0
  deriving Repr, BEq

inductive AttributePrefix where
  | value (expression : Expr)
  | subtype (id : SubtypeId)
  deriving Repr, BEq

inductive Choice where
  | value (expression : Expr)
  | range (range : DiscreteRange)
  | field (declaration : DeclId)
  | others
  deriving Repr, BEq

structure AggregateItem where
  choices : List Choice := []
  value : Expr
  deriving Repr, BEq
end

instance : Inhabited Expr := ⟨{type := ⟨0⟩, term := .literal (.number 0)}⟩
instance : Inhabited DiscreteRange := ⟨{left := default, right := default, direction := .to}⟩
instance : Inhabited AggregateItem := ⟨{value := default}⟩

inductive Resolution where
  | function_ (declaration : DeclId)
  | element (resolution : Resolution)
  | record (fields : List (DeclId × Resolution))
  deriving Repr, BEq, Inhabited

inductive Constraint where
  | none
  | scalar (range : DiscreteRange)
  | array (indices : List (Option DiscreteRange))
  | record (fields : List (DeclId × SubtypeId))
  deriving Repr, BEq, Inhabited

structure Subtype where
  base : TypeId
  /-- Subtype denoted by the type mark before an anonymous constraint or
  resolution indication. Section 7.4 compares these marks for disconnection. -/
  mark : Option SubtypeId := none
  /-- A subtype declaration that only names another subtype inherits its
  elaborated bounds. Its own identity still matters in disconnection rules. -/
  inherited : Option SubtypeId := none
  constraint : Constraint := .none
  /-- An access subtype constrains the designated object while retaining the access type's identity. -/
  designated : Option SubtypeId := none
  /-- Element subtype constrained separately from the outer array indices. -/
  element : Option SubtypeId := none
  resolution : Option Resolution := none
  declaration : Option DeclId := none
  deriving Repr, BEq, Inhabited

structure PhysicalUnit where
  declaration : DeclId
  scale : Rat
  deriving Repr, BEq, Inhabited

inductive TypeShape where
  | enumeration (literals : List Names.Designator)
  | integer | real | universalInteger | universalReal
  | physical (units : List PhysicalUnit)
  | array (indices : List SubtypeId) (element : SubtypeId)
  | record (fields : List (DeclId × SubtypeId))
  | access (designated : SubtypeId)
  /-- Public operations and private state occupy separate lexical regions. -/
  | protected_ (members implementation : ScopeId)
  | file (element : SubtypeId)
  /-- A formal generic type has nominal identity but no concrete representation. -/
  | interface_
  | incomplete
  deriving Repr, BEq, Inhabited

/-- Apply a composite subtype's constraints without changing its nominal type.
Record constraints retain the full list of fields in declaration order. -/
def Subtype.shape (sub : Subtype) (base : TypeShape) : TypeShape :=
  match base, sub.constraint with
  | .array indices child, _ => .array indices (sub.element.getD child)
  | .record _, .record fields => .record fields
  | _, _ => base

structure NominalType where
  shape : TypeShape
  firstSubtype : SubtypeId
  baseSubtype : SubtypeId
  declaration : Option DeclId := none
  name : String := ""
  deriving Repr, BEq, Inhabited

inductive ObjectClass where
  | constant | variable | signal | file | generic_ | parameter | field | loopParameter
  deriving Repr, BEq, Inhabited

/-- The declaration determines how a signal may be driven and what happens
when every source disconnects. Resolution alone does not make a signal guarded. -/
inductive SignalKind where
  /-- A signal declared without a kind. -/
  | ordinary
  /-- The block condition supplies its value directly, without a driver. -/
  | implicitGuard
  /-- Resolve the empty source vector after the final disconnection. -/
  | bus
  /-- Keep the last driving value after the final disconnection. -/
  | register
  deriving Repr, BEq, Inhabited

/-- Only BUS and REGISTER signals permit null transactions. -/
def SignalKind.guarded (kind : SignalKind) : Bool :=
  kind == .bus || kind == .register

/-- Expressions evaluated when a file declaration opens an external file. -/
structure FileOpening where
  /-- FILE_OPEN_KIND, defaulting to READ_MODE. -/
  mode : Expr
  /-- External name of the file, of type STRING. -/
  name : Expr
  deriving Repr, BEq, Inhabited

structure Object where
  subtype : SubtypeId
  class_ : ObjectClass
  mode : PortMode := .in_
  initial : Option Expr := none
  /-- Absent for a file declared closed and for all non-file objects. -/
  opening : Option FileOpening := none
  parameterClass : Option ObjectClass := none
  /-- Driving rules for signals, including interface signals and block guards. -/
  signalKind : SignalKind := .ordinary
  deriving Repr, BEq, Inhabited

structure Formal where
  declaration : Option DeclId := none
  name : Option Names.Designator := none
  subtype : SubtypeId
  class_ : ObjectClass
  mode : PortMode := .in_
  defaultValue : Option Expr := none
  deriving Repr, BEq, Inhabited

structure Callable where
  parameters : List Formal
  result : Option SubtypeId
  pure_ : Bool := true
  primitive : Option String := none
  completionOf : Option DeclId := none
  deriving Repr, BEq, Inhabited

inductive Binding where
  | subtype (id : SubtypeId)
  | object (object : Object)
  | enumeration (type : TypeId) (position : Nat)
  | unit (type : TypeId) (scale : Rat)
  | callable (signature : Callable)
  /-- The declaration selected at the alias site. Alias chains end at the original entity. -/
  | alias_ (target : DeclId)
  /-- A static object view, including selected scalars, fields and array aliases. -/
  | arrayAlias (view : Expr)
  deriving Repr, BEq, Inhabited

/-- A type-checked user attribute on one resolved declaration. Coverage of
aliases, ALL and OTHERS is resolved before elaborating individual instances. -/
structure AttributeBinding where
  /-- Declaration of the attribute designator. -/
  attributeId : DeclId
  /-- Declaration selected by the entity specification. -/
  target : DeclId
  /-- Expression to evaluate in the enclosing elaborated scope. -/
  value : Expr
  deriving Repr, Inhabited

/-- The anchor of an external pathname, independent of any particular instance. -/
inductive ExternalRoot where
  | absolute
  | relative (parents : Nat)
  | package_ (library : DeclId)
  deriving Repr, Inhabited

/-- An external object's class and subtype are known during analysis. The
identity of the target is established separately for each elaborated owner. -/
structure ExternalName where
  /-- Internal declaration used by the existing typed reference machinery. -/
  proxy : DeclId
  /-- Lexical position at which the pathname was analyzed. -/
  point : Names.Point
  /-- Statement references are evaluated after declarative elaboration. -/
  deferred : Bool
  /-- Root, enclosing concurrent region, or library. -/
  anchor : ExternalRoot
  /-- Path elements with their optional static generate indices. -/
  steps : List (Names.Designator × Option Expr)
  /-- Final object name, preserving extended identifier spelling. -/
  name : Names.Designator
  deriving Repr, Inhabited

structure Library where
  /-- Group declarations and their checked constituent declaration IDs in source order. -/
  groups : Array (DeclId × List DeclId) := #[]
  index : Units.Index
  names : Names.Environment
  types : Array NominalType := #[]
  subtypes : Array Subtype := #[]
  bindings : Array (Option Binding) := #[]
  /-- Public scope of the exact IEEE interface when its compiled body is linked. -/
  logicScope : Option ScopeId := none
  /-- Declaration scope linked to the embedded IEEE.NUMERIC_STD body. -/
  numericScope : Option ScopeId := none
  /-- Declaration scope linked to the embedded IEEE.NUMERIC_BIT body. -/
  numericBitScope : Option ScopeId := none
  /-- Public scope of the verified MATH_REAL declaration and body pair. -/
  mathRealScope : Option ScopeId := none
  /-- FIXED_GENERIC_PKG and its distinct instantiations with the verified embedded body. -/
  fixedScopes : List ScopeId := []
  /-- The embedded FLOAT_GENERIC_PKG template and its specializations. -/
  floatScopes : List ScopeId := []
  /-- Declaration bodies/statements have not yet been analyzed by this pass. -/
  pendingBodies : List UnitId := []
  /-- Treat statically provable runtime bounds failures as analysis errors.
  By default a check in a conditional branch runs only if execution reaches it. -/
  strictBounds : Bool := false
  /-- Package comparisons requiring elaborated generic values or bounds. -/
  pendingMaps : Array Units.GenericCheck := #[]
  /-- External references are never visible as ordinary declarations. -/
  externals : Array ExternalName := #[]
  /-- A package body's full constant declaration and the public deferred
  declaration refer to the same object. The body determines when it exists. -/
  constantCompletions : List (DeclId × DeclId) := []
  /-- Implicit constants capturing nonstatic specifications in declaration order. -/
  captures : List (DeclId × Nat) := []
  /-- Analyzed attribute specifications in source order. -/
  attributes : Array AttributeBinding := #[]
  /-- Subprograms whose bodies are supplied by a FOREIGN attribute. -/
  foreignBodies : List DeclId := []
  deriving Repr, Inhabited

/-- Read the analyzed signal kind without searching the source declaration list. -/
def Library.signalKind (library : Library) (id : DeclId) : SignalKind :=
  match library.bindings[id.index]?.join with
  | some (.object obj) => obj.signalKind
  | _ => .ordinary

end LeanVHDL.ResolvedCore.Semantic
