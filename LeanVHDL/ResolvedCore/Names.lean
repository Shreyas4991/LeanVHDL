/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Basic

/-!
# Name lookup and lexical visibility

The name environment records VHDL declarations, their scopes and the points where they
become visible. Lookup handles hiding, imports, selected names and overloaded declarations,
including operators and character literals.

A lookup point includes declaration order. A nested scope can therefore see only the
declarations that were visible when it opened.
-/

namespace LeanVHDL.ResolvedCore.Names

inductive Designator where
  | identifier (name : Identifier)
  | operatorSymbol (symbol : String)
  | characterLiteral (value : Char)
  deriving Repr, BEq, Inhabited

def Designator.key : Designator → String
  | .identifier name => "id:" ++ name.key
  | .operatorSymbol symbol => "op:" ++ symbol.toLower
  | .characterLiteral value => "char:" ++ String.singleton value

def Designator.spelling : Designator → String
  | .identifier name => name.spelling
  | .operatorSymbol symbol => "\"" ++ symbol ++ "\""
  | .characterLiteral value => "'" ++ String.singleton value ++ "'"

/-- Canonical spelling used by the predefined VHDL name attributes. -/
def Designator.simpleName : Designator → String
  | .identifier (.basic s) => VHDLFrontEnd.CST.foldBasic s
  | .operatorSymbol s => (Designator.operatorSymbol s.toLower).spelling
  | name => name.spelling

def Designator.ofToken (token : VHDLFrontEnd.CST.Token) : Designator :=
  if token.kind == .string then .operatorSymbol (String.ofList (token.text.toList.drop 1 |>.dropLast))
  else if token.kind == .character then .characterLiteral (token.text.toList[1]!)
  else .identifier (Identifier.ofToken token)

inductive ScopeKind where
  | root | library | entity | architecture | package_ | packageBody | context_
  | configuration | component | process_ | subprogram | block_ | generate
  | loop_ | record_ | protected_ | secondaryUnits
  deriving Repr, BEq, Inhabited

inductive DeclKind where
  | library | entity | architecture | package_ | packageBody | context_ | configuration
  | type_ | subtype_ | constant | signal | variable | sharedVariable | file
  | generic_ | port | parameter | function_ | procedure | enumerationLiteral
  | groupTemplate | group_
  | physicalUnit | component | alias_ | attribute_ | label | field | loopParameter
  /-- A signature selects one subprogram or enumeration literal at the alias declaration. -/
  | overloadAlias
  /-- A generic subprogram can be instantiated but cannot be called directly. -/
  | subprogramTemplate
  deriving Repr, BEq, Inhabited

def DeclKind.overloadable : DeclKind → Bool
  | .function_ | .procedure | .enumerationLiteral | .overloadAlias | .subprogramTemplate => true
  | _ => false

/-- The nominal base types that distinguish overloaded declarations (VHDL-2008 §4.5). -/
structure Profile where
  /-- Formal parameter base types in declaration order, including defaulted parameters. -/
  parameters : List TypeId := []
  /-- Result base type for a function or literal. Only a procedure has no result. -/
  result : Option TypeId := none
  deriving Repr, BEq, Inhabited

/-- An operator alias must name a function of the indicated arity (§4.5.2).
A character designator can only rename an enumeration literal (§6.6.1). -/
def Designator.acceptsAlias (name : Designator) (target : DeclKind) (arity : Nat) : Bool :=
  match name with
  | .identifier _ => true
  | .characterLiteral _ => target == .enumerationLiteral
  | .operatorSymbol op =>
    let op := op.toLower
    let both := ["+", "-", "and", "or", "xor", "nand", "nor", "xnor"]
    target == .function_ && match arity with
      | 1 => both.contains op || ["abs", "not", "??"].contains op
      | 2 => both.contains op || ["*", "/", "mod", "rem", "**", "&", "=", "/=", "<", "<=",
          ">", ">=", "?=", "?/=", "?<", "?<=", "?>", "?>=", "sll", "srl", "sla", "sra",
          "rol", "ror"].contains op
      | _ => false

inductive Signature where
  | ordinary
  /-- Header indexed, but its type marks have not been resolved yet. -/
  | pending
  /-- A conditional implicit operator is absent for this type category. -/
  | disabled
  | resolved (profile : Profile)
  deriving Repr, BEq, Inhabited

structure Declaration where
  name : Designator
  kind : DeclKind
  scope : ScopeId
  ordinal : Nat
  signature : Signature := .ordinary
  /-- A predefined operator can be hidden by an explicit homograph in its own region. -/
  predefined : Bool := false
  /-- Region exported by libraries, packages, components, records, etc. -/
  memberScope : Option ScopeId := none
  /-- Canonical entity of a resolved subprogram or literal alias, used for homography. -/
  overloadTarget : Option DeclId := none
  completionOf : Option DeclId := none
  origin : Origin := {}
  deriving Repr, BEq, Inhabited

structure Binding where
  /-- A library's `work` alias can differ from its logical library name. -/
  name : Designator
  target : DeclId
  ordinal : Nat
  deriving Repr, BEq, Inhabited

inductive UseTarget where
  | declaration (id : DeclId)
  | all (scope : ScopeId)
  deriving Repr, BEq, Inhabited

structure UseClause where
  target : UseTarget
  ordinal : Nat
  origin : Origin := {}
  deriving Repr, BEq, Inhabited

structure Scope where
  kind : ScopeKind
  parent : Option ScopeId := none
  /-- The enclosing region is visible only as far as this opening point. -/
  parentBefore : Nat := 0
  /-- Optional earlier lexical snapshot for a later-created analysis overlay. -/
  parentLimit : Option Nat := none
  declarations : List DeclId := []
  directBindings : List Binding := []
  uses : List UseClause := []
  deriving Repr, BEq, Inhabited

structure Environment where
  scopes : Array Scope := #[{kind := .root}]
  declarations : Array Declaration := #[]
  nextOrdinal : Nat := 1
  deriving Repr, BEq, Inhabited

/-- A lexical position, including the gap between hiding an outer object
and making its replacement visible (IEEE 1076-2008 §§12.2–12.3). -/
structure Point where
  /-- Innermost declarative region at this position. -/
  scope : ScopeId
  /-- Exclusive upper bound on the ordinal of a visible declaration. -/
  before : Nat
  /-- Object designators hidden during their own declaration, by canonical key.
  Selection through an explicit prefix still uses the selected region. -/
  hidden : List String := []
  deriving Repr, BEq, Inhabited

def Environment.point (env : Environment) (scope : ScopeId) : Point := {scope, before := env.nextOrdinal}

private def fail (code : ErrorCode) (message : String) (origin : Origin := {}) : Result α :=
  .error [{code, message, origin}]

private def getScope (env : Environment) (id : ScopeId) : Result Scope :=
  match env.scopes[id.index]? with
  | some scope => .ok scope
  | none => fail .invalidCore "invalid lexical scope reference"

def Environment.getDeclaration (env : Environment) (id : DeclId) : Result Declaration :=
  match env.declarations[id.index]? with
  | some declaration => .ok declaration
  | none => fail .invalidCore "invalid declaration reference"

/-- Declarations of the same overloadable entity are never homographs (§12.3).
Supply the IDs when comparing an alias with the original declaration. A pending
profile leaves the comparison undecided until both signatures are available. -/
def homographs (left right : Declaration) (leftId rightId : Option DeclId := none) : Option Bool :=
  let leftEntity := left.overloadTarget.orElse (fun _ => leftId)
  let rightEntity := right.overloadTarget.orElse (fun _ => rightId)
  if leftEntity.isSome && leftEntity == rightEntity then some false
  else if left.completionOf.isSome || right.completionOf.isSome || left.signature == .disabled || right.signature == .disabled then some false
  else if left.name.key != right.name.key then some false
  else if !left.kind.overloadable || !right.kind.overloadable then some true
  else match left.signature, right.signature with
    | .resolved a, .resolved b => some (a == b)
    | _, _ => none

def Environment.openScope (env : Environment) (kind : ScopeKind) (parent : ScopeId)
    : Result (ScopeId × Environment) := do
  let _ ← getScope env parent
  let id : ScopeId := ⟨env.scopes.size⟩
  return (id, {env with
    scopes := env.scopes.push {kind, parent := some parent, parentBefore := env.nextOrdinal}
    nextOrdinal := env.nextOrdinal + 1})

/-- Check the canonical target independently of the analyzer's binding table. -/
private def checkOverloadTarget (env : Environment) (d : Declaration) : Result Unit := do
  if let some target := d.overloadTarget then
    let original ← env.getDeclaration target
    unless d.kind == .overloadAlias && original.kind.overloadable &&
        original.kind != .overloadAlias && original.signature == d.signature &&
        d.signature != .pending && d.signature != .disabled do
      fail .invalidCore "incompatible overload alias target" d.origin
  else if d.kind == .overloadAlias && d.signature != .pending then
    fail .invalidCore "missing overload alias target" d.origin

/-- Register a declaration; unresolved overload profiles are checked on binding. -/
def Environment.declare (env : Environment) (scope : ScopeId) (name : Designator)
    (kind : DeclKind) (origin : Origin := {}) (signature : Signature := .ordinary)
    : Result (DeclId × Environment) := do
  let region ← getScope env scope
  if kind.overloadable then
    if signature == .ordinary then fail .invalidCore "overloadable declaration requires a signature" origin
  else if signature != .ordinary then fail .invalidCore "ordinary declaration cannot have an overload profile" origin
  let declaration : Declaration := {name, kind, scope, ordinal := env.nextOrdinal, signature, origin}
  checkOverloadTarget env declaration
  for previous in region.declarations do
    let other ← env.getDeclaration previous
    if homographs declaration other == some true then
      fail .duplicate s!"duplicate declaration '{name.spelling}'" origin
  let id : DeclId := ⟨env.declarations.size⟩
  return (id, {env with
    declarations := env.declarations.push declaration
    scopes := env.scopes.modify scope.index fun region => {region with declarations := region.declarations ++ [id]}
    nextOrdinal := env.nextOrdinal + 1})

/-- Resolve a pending overload profile and check for duplicate homographs.
An alias must identify the original declaration at the same time. -/
def Environment.bindProfile (env : Environment) (id : DeclId) (profile : Profile)
    (overloadTarget : Option DeclId := none) (predefined := false) : Result Environment := do
  let declaration ← env.getDeclaration id
  if !declaration.kind.overloadable then fail .invalidCore "cannot bind an ordinary declaration's profile" declaration.origin
  if declaration.signature != .pending then fail .invalidCore "overload profile is already bound" declaration.origin
  let updated := {declaration with signature := .resolved profile, overloadTarget, predefined}
  checkOverloadTarget env updated
  for otherId in (← getScope env declaration.scope).declarations do
    if otherId != id then
      let other ← env.getDeclaration otherId
      if predefined == other.predefined && homographs updated other id otherId == some true then
        fail .duplicate s!"duplicate overload of '{declaration.name.spelling}'" declaration.origin
  return {env with declarations := env.declarations.set! id.index updated}

def Environment.setMemberScope (env : Environment) (id : DeclId) (scope : ScopeId) : Result Environment := do
  let declaration ← env.getDeclaration id
  let _ ← getScope env scope
  if declaration.memberScope.isSome then fail .invalidCore "member scope is already set" declaration.origin
  return {env with declarations := env.declarations.set! id.index {declaration with memberScope := some scope}}

/-- Direct visibility (library clauses and implicit std/work bindings). -/
def Environment.bindDirect (env : Environment) (scope : ScopeId) (name : Designator)
    (target : DeclId) : Result Environment := do
  let region ← getScope env scope
  let _ ← env.getDeclaration target
  if region.directBindings.any (fun b => b.name.key == name.key && b.target == target) then return env
  let binding : Binding := {name, target, ordinal := env.nextOrdinal}
  return {env with
    scopes := env.scopes.modify scope.index fun region => {region with directBindings := region.directBindings ++ [binding]}
    nextOrdinal := env.nextOrdinal + 1}

/-- Potential visibility introduced by a selected or `.all` use clause. -/
def Environment.use (env : Environment) (scope : ScopeId) (target : UseTarget)
    (origin : Origin := {}) : Result Environment := do
  let _ ← getScope env scope
  match target with
  | .declaration id => let _ ← env.getDeclaration id; pure ()
  | .all id => let _ ← getScope env id; pure ()
  return {env with
    scopes := env.scopes.modify scope.index fun region =>
      {region with uses := region.uses ++ [{target, ordinal := env.nextOrdinal, origin}]}
    nextOrdinal := env.nextOrdinal + 1}

private def ownMatches (env : Environment) (scope : Scope) (name : Designator) (before : Nat) : List DeclId :=
  (scope.declarations.filter fun id => (env.declarations[id.index]?).any fun d =>
    d.name.key == name.key && d.ordinal < before && d.signature != .disabled && d.completionOf.isNone) ++
  (scope.directBindings.filterMap fun binding =>
    if binding.name.key == name.key && binding.ordinal < before then some binding.target else none)

private def useMatches (env : Environment) (scope : Scope) (name : Designator) (before : Nat) : List DeclId :=
  scope.uses.flatMap fun clause =>
    if clause.ordinal ≥ before then [] else
    match clause.target with
    | .declaration id =>
      if (env.declarations[id.index]?).any (fun d => d.name.key == name.key && d.signature != .disabled && d.completionOf.isNone) then [id] else []
    | .all id =>
      -- Use visibility is not re-exported transitively by a package.
      ((env.scopes[id.index]?).map (·.declarations) |>.getD []).filter fun id =>
        (env.declarations[id.index]?).any (fun d => d.name.key == name.key && d.ordinal < clause.ordinal && d.signature != .disabled && d.completionOf.isNone)

private def hiddenBy (env : Environment) (closer : List DeclId) (id : DeclId) : Result Bool := do
  let declaration ← env.getDeclaration id
  for otherId in closer do
    let other ← env.getDeclaration otherId
    match homographs other declaration otherId id with
    | some true => return true
    | some false => pure ()
    | none => fail .unsupported s!"overload profiles of '{declaration.name.spelling}' must be resolved before semantic lookup" declaration.origin
  return false

/-- Resolve a simple name at a lexical point, preserving overload candidates and
ambiguity. Directly visible homographs take precedence over use visibility. -/
def Environment.lookup (env : Environment) (point : Point) (name : Designator) : Result (List DeclId) := do
  if point.before > env.nextOrdinal then fail .invalidCore "lookup point is beyond the indexed environment"
  if point.hidden.contains name.key then return []
  let rec walk : Nat → Point → Result (List DeclId × List DeclId)
    | 0, _ => fail .invalidCore "cyclic lexical scope parents"
    | fuel+1, point => do
      let scope ← getScope env point.scope
      let own := ownMatches env scope name point.before |>.eraseDups
      let used := useMatches env scope name point.before
      let (outer, outerUsed) ← match scope.parent with
        | none => pure ([], [])
        | some parent => walk fuel {scope := parent, before := min point.before (scope.parentLimit.getD scope.parentBefore)}
      let mut direct := own
      for id in outer do
        if !(← hiddenBy env own id) then direct := direct ++ [id]
      return (direct.eraseDups, (used ++ outerUsed).eraseDups)
  let (direct, used) ← walk (env.scopes.size + 1) point
  let mut result := direct
  for id in used do
    if !(← hiddenBy env direct id) then result := result ++ [id]
  return result.eraseDups

/-- Collect potentially visible declarations before type-dependent homograph hiding.
The analyzer resolves their profiles, then calls `lookup` for final visibility. -/
def Environment.potentialCandidates (env : Environment) (point : Point) (name : Designator) : Result (List DeclId) :=
  let rec walk : Nat → Point → Result (List DeclId)
    | 0, _ => fail .invalidCore "cyclic lexical scopes"
    | fuel+1, point => do
      let scope ← getScope env point.scope
      let current := ownMatches env scope name point.before ++ useMatches env scope name point.before
      match scope.parent with
      | none => pure current.eraseDups
      | some parent => return (current ++ (← walk fuel {scope := parent, before := min point.before (scope.parentLimit.getD scope.parentBefore)})).eraseDups
  if point.hidden.contains name.key then .ok [] else walk (env.scopes.size+1) point

def Environment.lookupOne (env : Environment) (point : Point) (name : Designator) : Result DeclId := do
  match ← env.lookup point name with
  | [id] => return id
  | [] => fail .unresolvedName s!"unknown declaration '{name.spelling}'"
  | _ => fail .ambiguous s!"ambiguous declaration '{name.spelling}'"

/-- Select an already-resolved overload by nominal parameter/result types. -/
def Environment.selectOverload (env : Environment) (candidates : List DeclId)
    (parameters : List TypeId) (result : Option TypeId := none) : Result DeclId := do
  let mut selected : List DeclId := []
  for id in candidates do
    let declaration ← env.getDeclaration id
    match declaration.signature with
    | .pending => fail .unsupported "overload profile has not been resolved" declaration.origin
    | .ordinary | .disabled => pure ()
    | .resolved profile =>
      if profile.parameters == parameters && (result.isNone || result == profile.result) then
        selected := selected ++ [declaration.overloadTarget.getD id]
  match selected.eraseDups with
  | [id] => return id
  | [] => fail .typeMismatch "no matching overload"
  | _ => fail .ambiguous "multiple matching overloads"

/-- Among otherwise visible homographs, an explicit subprogram hides its
predefined counterpart. Apply this after the visibility point is known so
earlier uses can still denote the implicit operation. -/
def Environment.preferExplicit (env : Environment) (ids : List DeclId) : List DeclId :=
  ids.filter fun id =>
    let d := env.declarations[id.index]!
    !d.predefined || !ids.any fun other =>
      let o := env.declarations[other.index]!
      !o.predefined && homographs d o id other == some true

/-- Inspect declarations immediately within an indexed member region. Type-directed
analysis must additionally check whether a given expression/name may select it. -/
def Environment.selectMember (env : Environment) (headId : DeclId) (name : Designator)
    : Result (List DeclId) := do
  let declaration ← env.getDeclaration headId
  let some scope := declaration.memberScope
    | fail .unresolvedName s!"'{declaration.name.spelling}' has no member region" declaration.origin
  let region ← getScope env scope
  let matchesName := region.declarations.filter fun id =>
    (env.declarations[id.index]?).any (fun d => d.name.key == name.key && d.signature != .disabled && d.completionOf.isNone)
  return env.preferExplicit matchesName

/-- Resolve a structured selected name, without splitting extended identifiers at dots. -/
def Environment.resolveSelected (env : Environment) (point : Point)
    (parts : List Designator) : Result (List DeclId) := do
  let first :: rest := parts | fail .unresolvedName "empty selected name"
  let mut candidates ← env.lookup point first
  for part in rest do
    let [headId] := candidates
      | fail (if candidates.isEmpty then .unresolvedName else .ambiguous) "selected-name prefix is not unique"
    let declaration ← env.getDeclaration headId
    if declaration.kind != .library && declaration.kind != .package_ then
      fail .unsupported "value and record selections require type-directed name resolution" declaration.origin
    candidates ← env.selectMember headId part
  if candidates.isEmpty then fail .unresolvedName "unknown selected declaration"
  return candidates

/-- Structural validation of an index. Pending profiles are legal here; fully
resolved analysis will additionally require that none remain. -/
def Environment.validate (env : Environment) : Result Unit := do
  let invalid (message : String) : Result Unit := fail .invalidCore message
  if env.scopes.isEmpty || env.nextOrdinal == 0 then invalid "missing root scope/visibility clock"
  for index in [:env.scopes.size] do
    let scope := env.scopes[index]!
    let sid : ScopeId := ⟨index⟩
    if index == 0 then
      if scope.kind != .root || scope.parent.isSome then invalid "invalid root scope"
    else
      let some parent := scope.parent | invalid "non-root scope has no parent"
      if parent.index ≥ index || scope.parentBefore ≥ env.nextOrdinal then invalid "invalid scope parent/opening point"
      if scope.kind == .root || scope.parentBefore ≤ env.scopes[parent.index]!.parentBefore then
        invalid "scope opens before its parent"
    if let some limit := scope.parentLimit then
      if limit > scope.parentBefore then invalid "lexical overlay refers past its opening point"
    if scope.declarations.eraseDups != scope.declarations then invalid "duplicate scope members"
    for id in scope.declarations do
      if (← env.getDeclaration id).scope != sid then invalid "scope/declaration ownership mismatch"
    for binding in scope.directBindings do
      let _ ← env.getDeclaration binding.target
      if binding.ordinal ≥ env.nextOrdinal || (← env.getDeclaration binding.target).ordinal ≥ binding.ordinal then
        invalid "invalid direct binding ordinal"
    for clause in scope.uses do
      if clause.ordinal ≥ env.nextOrdinal || clause.ordinal ≤ scope.parentBefore then invalid "invalid use-clause ordinal"
      match clause.target with
      | .declaration id =>
        if (← env.getDeclaration id).ordinal ≥ clause.ordinal then invalid "use clause refers forward to a declaration"
      | .all id =>
        if (← getScope env id).parentBefore ≥ clause.ordinal then invalid "use clause refers forward to a region"
  let ordinals := (env.scopes.toList.drop 1).map (·.parentBefore) ++
    env.declarations.toList.map (·.ordinal) ++
    env.scopes.toList.flatMap (fun scope => scope.directBindings.map (·.ordinal) ++ scope.uses.map (·.ordinal))
  if (Std.HashSet.ofList ordinals).size != ordinals.length then invalid "duplicate visibility ordinals"
  let mut homographGroups : Std.HashMap (Nat × String) (List DeclId) := {}
  for index in [:env.declarations.size] do
    let declaration := env.declarations[index]!
    let id : DeclId := ⟨index⟩
    let scope ← getScope env declaration.scope
    if !scope.declarations.contains id || declaration.ordinal ≥ env.nextOrdinal || declaration.ordinal ≤ scope.parentBefore then invalid "invalid declaration ownership/ordinal"
    if let some target := declaration.completionOf then
      let original ← env.getDeclaration target
      if original.name.key != declaration.name.key || original.kind != declaration.kind ||
          original.signature != declaration.signature || original.ordinal ≥ declaration.ordinal then
        invalid "invalid declaration completion"
    checkOverloadTarget env declaration
    if declaration.kind.overloadable == (declaration.signature == .ordinary) then invalid "invalid signature category"
    if let some memberScope := declaration.memberScope then let _ ← getScope env memberScope; pure ()
    -- Homographs must share both scope and designator. Compare each such pair
    -- once, instead of comparing every prelude character literal with every name.
    let key := (declaration.scope.index,declaration.name.key)
    let previous := homographGroups.getD key []
    for otherId in previous do
      let other ← env.getDeclaration otherId
      if declaration.predefined == other.predefined && homographs declaration other id otherId == some true then
        invalid "duplicate homographs in declaration region"
    homographGroups := homographGroups.insert key (id :: previous)

end LeanVHDL.ResolvedCore.Names
