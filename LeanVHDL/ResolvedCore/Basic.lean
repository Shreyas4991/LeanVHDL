/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.CST
import LeanVHDL.Standard.StdLogic1164
import LeanVHDL.Standard.Builtins

/-!
# Shared source references and scalar designs

The core data types identify VHDL declarations, objects and instances and record where they
came from. Each kind of reference has its own identifier type, so an object index and a
driver index remain distinct in Lean.

The scalar `Design` groups objects, processes, drivers and port bindings into tables. Signal
assignments retain their waveform elements and delay expressions for later analysis.
-/

namespace LeanVHDL.ResolvedCore
open VHDLFrontEnd

inductive RefKind where
  | type_ | subtype_ | object | subprogram | instance | process | driver
  | declaration | scope | libraryUnit
  deriving Repr, BEq, DecidableEq, Inhabited

structure Id (kind : RefKind) where
  index : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

abbrev TypeId := Id .type_
abbrev SubtypeId := Id .subtype_
abbrev ObjectId := Id .object
abbrev SubprogramId := Id .subprogram
abbrev InstanceId := Id .instance
abbrev ProcessId := Id .process
abbrev DriverId := Id .driver
abbrev DeclId := Id .declaration
abbrev ScopeId := Id .scope
abbrev UnitId := Id .libraryUnit

inductive Identifier where
  | basic (spelling : String)
  | extended (spelling : String)
  deriving Repr, BEq, Inhabited

def Identifier.key : Identifier → String
  | .basic spelling => VHDLFrontEnd.CST.foldBasic spelling
  | .extended spelling => spelling

def Identifier.spelling : Identifier → String
  | .basic spelling | .extended spelling => spelling

def Identifier.ofToken (token : CST.Token) : Identifier :=
  if token.kind == .extendedIdentifier then .extended token.text else .basic token.text

/-- Recover the identifier kind of a library or top name supplied outside
the syntax tree. Extended identifiers retain their delimiters and case. -/
def Identifier.ofSpelling (name : String) : Identifier :=
  if name.startsWith "\\" then .extended name else .basic name

structure Origin where
  source : Nat := 0
  span : Option CST.Span := none
  deriving Repr, BEq, Inhabited

inductive ErrorCode where
  | unsupported | duplicate | unresolvedName | unknownLibrary | unknownPackage
  | typeMismatch | invalidLiteral | invalidBinding | invalidPortMap
  | ambiguous | recursiveHierarchy | cyclicDependency | invalidDriver | invalidCore
  /-- Execution reached the end of a function without producing a result. -/
  | missingReturn
  /-- A postponed process tried to start another delta after the time step settled. -/
  | postponedDelta
  /-- Simulation still had scheduled transactions after the configured delta bound. -/
  | deltaLimit
  /-- A simulation exhausted the update or instruction budget. -/
  | executionLimit
  deriving Repr, BEq, Inhabited

structure Diagnostic where
  code : ErrorCode
  message : String
  origin : Origin
  path : String := ""
  deriving Repr, BEq, Inhabited

abbrev Diagnostics := List Diagnostic
abbrev Result := Except Diagnostics

/-- A parsed design file together with its identity during analysis. -/
structure SourceFile where
  /-- Name used for source diagnostics, usually a path or a quotation label. -/
  name : String
  /-- Concrete syntax of the complete file, including its context clauses. -/
  tree : CST.Tree
  /-- Logical library into which the file's design units are analyzed. -/
  library : String := "work"
  deriving Repr, Inhabited

inductive Direction where
  | to | downto
  deriving Repr, BEq, Inhabited

inductive TypeDef where
  | boolean | bit | stdULogic | integer | time
  | array (element : TypeId)
  deriving Repr, BEq, Inhabited

structure TypeDecl where
  name : String
  definition : TypeDef
  deriving Repr, BEq, Inhabited

inductive Constraint where
  | unconstrained
  | scalarRange (left right : Int) (direction : Direction)
  | indexRange (left right : Int) (direction : Direction)
  deriving Repr, BEq, Inhabited

structure SubtypeDecl where
  name : String
  base : TypeId
  constraint : Constraint := .unconstrained
  resolution : Option SubprogramId := none
  deriving Repr, BEq, Inhabited

inductive Value where
  | boolean (value : Bool)
  | bit (value : Bool)
  | logic (value : Logic)
  | integer (value : Int)
  /-- Exact femtoseconds, the fixed resolution of this initial implementation. -/
  | time (femtoseconds : Int)
  | array (elements : List Value)
  deriving Repr, BEq, Inhabited

inductive ArgumentClass where
  | value | signal
  deriving Repr, BEq, Inhabited

structure Parameter where
  type : TypeId
  class_ : ArgumentClass := .value
  deriving Repr, BEq, Inhabited

structure Subprogram where
  packageName : String
  name : String
  parameters : List Parameter
  result : TypeId
  builtin : Builtin
  deriving Repr, BEq, Inhabited

inductive SignalAttribute where
  | event | lastValue
  deriving Repr, BEq, Inhabited

mutual
inductive ExprTerm where
  | literal (value : Value)
  | read (object : ObjectId)
  | call (subprogram : SubprogramId) (arguments : List Expr)
  | attribute (object : ObjectId) (kind : SignalAttribute)
  | index (array : ObjectId) (index : Expr)
  deriving Repr, BEq, Inhabited

structure Expr where
  type : TypeId
  term : ExprTerm
  origin : Origin := {}
  deriving Repr, BEq, Inhabited
end

inductive PortMode where
  | in_ | out | inout | buffer
  /-- A port usable only as an actual of another linkage port. -/
  | linkage
  deriving Repr, BEq, Inhabited

inductive ObjectKind where
  | signal | port (mode : PortMode) | constant | variable
  deriving Repr, BEq, Inhabited

structure ObjectDecl where
  name : Identifier
  kind : ObjectKind
  subtype : SubtypeId
  owner : InstanceId
  initial : Option Value := none
  /-- A port connected directly to an enclosing signal denotes the same net. -/
  aliasOf : Option ObjectId := none
  origin : Origin
  deriving Repr, BEq, Inhabited

inductive DelayMechanism where
  | transport
  /-- `none` means the default rejection time is the first waveform delay. -/
  | inertial (reject : Option Expr)
  deriving Repr, BEq, Inhabited

structure WaveformElement where
  value : Expr
  after : Expr
  deriving Repr, BEq, Inhabited

inductive Stmt where
  | schedule (driver : DriverId) (waveform : List WaveformElement) (delay : DelayMechanism)
  | variableWrite (target : ObjectId) (value : Expr)
  | branch (condition : Expr) (yes no : List Stmt)
  | null_
  deriving Repr, BEq, Inhabited

structure Process where
  name : String
  owner : InstanceId
  sensitivity : List ObjectId
  locals : List ObjectId := []
  body : List Stmt
  concurrentAssignment : Bool := false
  origin : Origin
  deriving Repr, BEq, Inhabited

structure Driver where
  target : ObjectId
  owner : ProcessId
  origin : Origin
  deriving Repr, BEq, Inhabited

inductive Actual where
  | expression (value : Expr)
  | open_
  deriving Repr, BEq, Inhabited

structure PortBinding where
  formal : ObjectId
  actual : Actual
  deriving Repr, BEq, Inhabited

structure Instance where
  label : String
  library : String
  entity : Identifier
  architecture : Identifier
  parent : Option InstanceId
  children : List InstanceId := []
  ports : List ObjectId := []
  bindings : List PortBinding := []
  objects : List ObjectId := []
  processes : List ProcessId := []
  origin : Origin
  deriving Repr, BEq, Inhabited

structure PackageDecl where
  name : String
  /-- Some packages are recognized but their exports are not implemented yet. -/
  implemented : Bool
  deriving Repr, BEq, Inhabited

structure Design where
  sources : Array SourceFile
  types : Array TypeDecl
  subtypes : Array SubtypeDecl
  subprograms : Array Subprogram
  packages : Array PackageDecl
  objects : Array ObjectDecl
  instances : Array Instance
  processes : Array Process
  drivers : Array Driver
  root : InstanceId
  deriving Repr, Inhabited

structure TopLevel where
  entity : String
  architecture : Option String := none
  library : String := "work"
  deriving Repr, Inhabited

end LeanVHDL.ResolvedCore
