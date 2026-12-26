/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Validate
import LeanVHDL.ResolvedCore.Semantic.BitString
import LeanVHDL.ResolvedCore.Semantic.Conformance
import LeanVHDL.Standard.Bootstrap
import LeanVHDL.ResolvedCore.Resolve

/-!
# Resolving declarations, types and expressions

The declaration analyzer turns an indexed set of VHDL units into a typed library. It
resolves type marks, object declarations and subprogram profiles, then uses contextual types
to interpret literals, calls, selections and aggregates.

`analyzeExpression` and `analyzeSubtype` also support queries at a chosen point in a scope.
They return the updated library because a query can introduce new constrained subtypes.
-/

namespace LeanVHDL.ResolvedCore.Semantic
open VHDLFrontEnd

private structure State where
  library : Library
  resolved : List DeclId := []
  /-- After declaration analysis every existing binding is complete. During
  declaration analysis a type can instead be reserved but still incomplete. -/
  bindingsComplete : Bool := false
  /-- Association syntax can name LINKAGE ports without reading them. -/
  linkageName : Bool := false
  /-- Only this occurrence names an object in the child interface. Index
  expressions, even a repeated spelling, use the caller's visibility. -/
  formalRoot : Option (CST.Token × DeclId) := none
  /-- During aggregate overload resolution, hold the first bounds error
  until we know which nominal type the association denotes. -/
  pendingBounds : Option Diagnostics := none
  busy : List DeclId := []
  /-- Only interface defaults may refer to a still-deferred constant (§4.8). -/
  defaultPoint : Option Names.Point := none
  deriving Inhabited
private abbrev AnalyzeM := StateT State (Except Diagnostics)

private def fail (origin : Origin) (code : ErrorCode) (message : String) : AnalyzeM α :=
  liftM (errorAt origin code message)
private def lib : AnalyzeM Library := return (← get).library
private def modifyLibrary (f : Library → Library) : AnalyzeM Unit :=
  modify fun state => {state with library := f state.library}
private def declaration (id : DeclId) : AnalyzeM Names.Declaration := do
  liftM ((← lib).names.getDeclaration id)
private def subtype (id : SubtypeId) : AnalyzeM Subtype := do
  let some subtype := (← lib).subtypes[id.index]? | fail {} .invalidCore "invalid semantic subtype"
  return subtype
private def shape (id : TypeId) : AnalyzeM TypeShape := do
  let some type := (← lib).types[id.index]? | fail {} .invalidCore "invalid semantic type"
  return type.shape
private def first (id : TypeId) : AnalyzeM SubtypeId := do
  let some type := (← lib).types[id.index]? | fail {} .invalidCore "invalid semantic type"
  return type.firstSubtype
private def baseOf (id : TypeId) : AnalyzeM SubtypeId := do
  let some type := (← lib).types[id.index]? | fail {} .invalidCore "invalid nominal type"
  return type.baseSubtype
private def addSubtype (value : Subtype) : AnalyzeM SubtypeId := do
  if let some (_, index) := (← lib).subtypes.toList.zipIdx.find? (fun (s, _) => s == value) then return ⟨index⟩
  let id : SubtypeId := ⟨(← lib).subtypes.size⟩
  modifyLibrary fun library => {library with subtypes := library.subtypes.push value}
  return id
private def setBinding (id : DeclId) (binding : Binding) : AnalyzeM Unit :=
  modifyLibrary fun library => {library with bindings := library.bindings.set! id.index (some binding)}
private def site (id : DeclId) : AnalyzeM Units.DeclarationSite := do
  let candidates := (← lib).index.declarations.toList.filter (·.declaration == id)
  let some site := candidates.getLast? | fail (← declaration id).origin .unsupported "declaration has no source definition"
  return site
private def setShape (id : TypeId) (value : TypeShape) : AnalyzeM Unit :=
  modifyLibrary fun library => {library with types := library.types.modify id.index (fun t => {t with shape := value})}
private def setFirstConstraint (id : TypeId) (constraint : Constraint) : AnalyzeM Unit := do
  let sid ← first id
  modifyLibrary fun library => {library with subtypes := library.subtypes.modify sid.index (fun s => {s with constraint})}
private def numericType (id : TypeId) : AnalyzeM Bool := return numeric (← lib) id
private def integralType (id : TypeId) : AnalyzeM Bool := return integral (← lib) id

private def originAt (point : Names.Point) (tree : CST.Tree) : AnalyzeM Origin := do
  let library ← lib
  if let some (scope, source) := library.index.rootSite then
    if scope == point.scope then return View.origin source tree
  let mut current := some point.scope
  for _ in [:library.names.scopes.size + 1] do
    if let some sid := current then
      if let some unit := library.index.units.find? (fun unit => unit.scope == sid || unit.contextScope == sid) then
        return View.origin unit.origin.source tree
      current := (library.names.scopes[sid.index]?).bind (·.parent)
  return View.origin 0 tree

private def TypeShape.matchesFile : TypeShape → Bool
  | .file _ => true | _ => false

/-- Infer a right bound when a generic supplies the left endpoint.
Compute in position numbers so that enumeration indices work too. A
null result can extend one position outside the index subtype. -/
private def positionalEndpoint (index : SubtypeId) (left : Expr) (direction : Direction)
    (length : Nat) (origin : Origin) : AnalyzeM Expr := do
  let type := (← subtype index).base
  let base ← baseOf type
  let staticness := left.staticness
  let position : Expr := {
    type := Builtin.integer, staticness, origin, term := .attribute_ (.subtype base) "pos" [left]}
  let integer := Builtin.universalInteger
  let start : Expr := {type := integer, staticness, origin, term := .convert integer position}
  let step := numberExpr integer (Rat.ofInt (Int.ofNat length - 1)) origin
  let op := if direction == .to then "+" else "-"
  let last : Expr := {type := integer, staticness, origin, term := .call (.primitive op) [start, step]}
  let result := if length == 0 then base else index
  return {type, staticness, origin, term := .attribute_ (.subtype result) "val" [last]}

/-- A positional dimension starts at the index subtype's left bound
when no enclosing constraint supplies that bound. -/
private def positionalRange (index : SubtypeId) (length : Nat) (origin : Origin) :
    AnalyzeM DiscreteRange := do
  let indexSubtype ← subtype index
  let (left, direction) ← if let .scalar range := indexSubtype.constraint then pure (range.left, range.direction)
    else match ← shape indexSubtype.base with
      | .enumeration _ => pure ({type := indexSubtype.base, term := .literal (.enumeration 0), staticness := .local, origin := origin}, Direction.to)
      | _ => fail origin .unsupported "array literal needs a known index left bound"
  let some leftValue := staticValue (← lib) left >>= rank? | do
    let right ← positionalEndpoint index left direction length origin
    return {left, right, direction}
  -- An unconstrained INTEGER index can inherit a universal bound from
  -- STANDARD. Both inferred bounds must use the same nominal index type.
  let left := if left.type == Builtin.universalInteger then
      numberExpr indexSubtype.base (Rat.ofInt leftValue) left.origin
    else left
  let rightValue := if direction == .to then leftValue + length - 1 else leftValue - length + 1
  let right ← match ← shape indexSubtype.base with
    | .enumeration literals =>
      if rightValue < 0 || rightValue ≥ literals.length then fail origin .typeMismatch "literal length exceeds enumeration index range"
      pure ({type := indexSubtype.base, term := .literal (.enumeration rightValue.toNat), staticness := .local, origin} : Expr)
    | _ => pure (numberExpr indexSubtype.base (Rat.ofInt rightValue) origin)
  return {left, right, direction}

/-- Retain an explicit constraint, otherwise infer one from a string literal. -/
private def arraySubtypeForLength (type : TypeId) (context : SubtypeId) (length : Nat) (origin : Origin) :
    AnalyzeM SubtypeId := do
  let parent ← subtype context
  if let .array [some _] := parent.constraint then return context
  let .array [index] _ ← shape type | fail origin .unsupported "literal requires a one-dimensional array"
  let range ← positionalRange index length origin
  addSubtype {parent with constraint := .array [some range], declaration := none}

/-- A subaggregate describes the trailing dimensions of a single array.
Its internal type has no source declaration or visible operations. Only
the outer expression can escape as a value of the declared array type. -/
private def rowContext (indices : List SubtypeId) (element : SubtypeId)
    (ranges : List (Option DiscreteRange)) : AnalyzeM SubtypeId := do
  let base : TypeId := ⟨(← lib).types.size⟩
  let sid ← addSubtype {base, constraint := .array ranges}
  let row : NominalType := {shape := .array indices element, firstSubtype := sid, baseSubtype := sid}
  modifyLibrary fun library => {library with types := library.types.push row}
  return sid

/-- Infer a contiguous named dimension. A single range can also be null.
When bounds come from choices the surrounding constraint supplies only
the direction. Assignment checks lengths separately. -/
private def namedRange (index : SubtypeId) (bounds : Option DiscreteRange)
    (points : List Int) (items : List AggregateItem) (origin : Origin) : AnalyzeM DiscreteRange := do
  let indexType ← subtype index
  let direction := bounds.map (·.direction) |>.getD (match indexType.constraint with
    | .scalar r => r.direction | _ => .to)
  let some lo := points.min? | do
    let [{choices := [.range r], ..}] := items | fail origin .typeMismatch "empty aggregate choices"
    return if r.direction == direction then r else {r with direction, left := r.right, right := r.left}
  let hi := points.max?.getD lo
  unless hi - lo + 1 == points.length do
    fail origin .typeMismatch "array aggregate choices leave a gap"
  let number := integral (← lib) indexType.base
  let bound := fun (n : Int) => ({
    type := indexType.base, staticness := .local, origin
    term := .literal (if number then .number (Rat.ofInt n) else .enumeration n.toNat)} : Expr)
  return {
    direction, left := bound (if direction == .to then lo else hi),
    right := bound (if direction == .to then hi else lo)}

/-- Inferred rows must agree on both endpoints, even if their lengths match. -/
private def sameRanges (library : Library) (a b : List (Option DiscreteRange)) : Bool :=
  a.length == b.length && (a.zip b).all fun
    | (some x, some y) => x == y || (x.direction == y.direction &&
        [(x.left, y.left), (x.right, y.right)].all fun (l, r) =>
          (staticValue library l).any fun v => staticValue library r == some v)
    | _ => false

/-- A subtype constraint cannot decide between two otherwise legal
interpretations. Check it immediately outside speculative aggregate resolution. -/
private def boundsFailure (origin : Origin) (message : String) : AnalyzeM Unit := do
  match (← get).pendingBounds with
  | none => fail origin .typeMismatch message
  | some [] =>
    modify fun state => {state with pendingBounds := some [{code := .typeMismatch, message, origin}]}
  | some (_ :: _) => pure ()

private def expectType (point : Names.Point) (tree : CST.Tree) (expected : Option SubtypeId) (expression : Expr) : AnalyzeM Expr := do
  let origin ← originAt point tree
  -- Untyped integer operands and intermediate universal results have no
  -- contextual subtype. Apply the implementation range from STANDARD
  -- before a comparison can fold a large value to BOOLEAN (§9.5).
  if expression.type == Builtin.universalInteger && expression.subtype.isNone then
    if let some value := staticValue (← lib) expression then
      let bounds ← subtype (← first Builtin.universalInteger)
      unless valueFits (← lib) bounds value do
        fail origin .invalidLiteral "universal integer exceeds the supported range"
  if let some sid := expression.subtype then
    if let some value := staticValue (← lib) expression then
      if !valueFits (← lib) (← subtype sid) value then boundsFailure origin "static expression violates its result subtype"
  if let .call callee args := expression.term then
    let operator ← match callee with
      | .primitive name => pure (some name)
      | .declaration id => match (← lib).bindings[id.index]?.join with
        | some (.callable c) => pure c.primitive | _ => pure none
    -- Numeric vector division reports a DIVMOD assertion at evaluation time.
    if !Builtin.numericVector expression.type && operator.any (fun op => ["/", "mod", "rem"].contains op) then
      if let some rhs := args[1]? then
        if staticValue (← lib) rhs == some (.number 0) then fail origin .invalidLiteral "division by zero in a static denominator"
  if let some sid := expected then
    let context ← subtype sid
    if context.base != expression.type then fail origin .typeMismatch "expression has a different nominal type"
    if let some value := staticValue (← lib) expression then
      if !valueFits (← lib) context value then boundsFailure origin "static expression violates its subtype constraint"
    let requiresCheck := context.designated.isSome || match context.constraint with
      | .none => false | .array ranges => ranges.any Option.isSome | .record fields => !fields.isEmpty | .scalar _ => true
    if requiresCheck && expression.subtype != some sid then
      return {
        type := expression.type, subtype := some sid, term := .checkSubtype sid expression,
        staticness := expression.staticness, origin}
  return {expression with origin}

/-- Bind an overload and link a conforming body to its earlier declaration. -/
private def bindProfile (id : DeclId) (signature : Callable) : AnalyzeM Unit := do
  let params ← signature.parameters.mapM fun p => return (← subtype p.subtype).base
  let result ← signature.result.mapM fun r => return (← subtype r).base
  let profile : Names.Profile := {parameters := params, result}
  let d ← declaration id
  let library ← lib
  let body := (library.index.declarations.find? (·.declaration == id)).any (fun s => s.tree.kind? == some .subprogramBody)
  let mut originals := (library.names.scopes[d.scope.index]!).declarations.filter (fun other => other != id)
  if let some (owner, _) := library.index.protectedBodies.find? (·.2 == d.scope) then
    if let some members := library.names.declarations[owner.index]!.memberScope then
      originals := originals ++ library.names.scopes[members.index]!.declarations
  if let some spec := library.index.packageSpecification? d.scope then
    originals := originals ++ library.names.scopes[spec.index]!.declarations

  let candidate := originals.find? fun other =>
    (library.names.declarations[other.index]?).any (fun old => old.name.key == d.name.key && old.kind == d.kind &&
      old.signature == .resolved profile && !old.predefined && old.ordinal < d.ordinal && old.completionOf.isNone)
  if body && candidate.isSome then
    let original := candidate.getD id
    if let some (.callable old) := library.bindings[original.index]! then
      unless Conformance.specifications library.names (← site original) (← site id) old signature do
        fail d.origin .invalidBinding "subprogram body does not conform to its declaration"
    let originalBody := library.index.declarations.toList.any (fun s => s.declaration == original && s.tree.kind? == some .subprogramBody)
    if originalBody then fail d.origin .duplicate "two subprogram bodies complete the same profile"
    if library.names.declarations.any (fun other => other.completionOf == some original) then
      fail d.origin .duplicate "subprogram declaration already has a body"
    modifyLibrary fun library => {library with names := {library.names with declarations := library.names.declarations.set! id.index {d with signature := .resolved profile, completionOf := some original}}}
    setBinding id (.callable {signature with completionOf := some original})
  else
    let env ← library.names.bindProfile id profile (predefined := library.index.implicitOperators.any (·.declaration == id))
    modifyLibrary fun library => {library with names := env}
    setBinding id (.callable signature)

/-- An access subelement makes a composite ineligible as a signal, constant,
attribute or file element. Stop at an access type so recursive links cannot cycle. -/
private def containsAccess (library : Library) (root : SubtypeId) : Bool :=
  let rec visit : Nat → SubtypeId → Bool
    | 0, _ => false
    | fuel + 1, sid =>
      match library.subtypes[sid.index]? with
      | none => false
      | some sub =>
        match library.types[sub.base.index]?.map NominalType.shape with
        | some (.access _) => true
        | some (.array _ element) => visit fuel element
        | some (.record fields) => fields.any fun field => visit fuel field.2
        | _ => false
  visit library.types.size root

/-- A constrained outer range is insufficient if an array element or
record field is still open. Stop at an access value, since its designated
object acquires its own constraints at allocation. File elements have
additional restrictions on the kinds of subelements they can contain. -/
def fullyConstrained (library : Library) (root : SubtypeId)
    (fileElement := false) : Bool :=
  let rec visit : Nat → SubtypeId → Bool
    | 0, _ => false
    | fuel + 1, sid =>
      let sub := library.subtypes[sid.index]!
      match sub.shape library.types[sub.base.index]!.shape with
      | .array indices child =>
        match sub.constraint with
        | .array ranges => ranges.length == indices.length && ranges.all Option.isSome && visit fuel child
        | _ => false
      | .record fields => fields.all fun (_, child) => visit fuel child
      | .file _ | .access _ | .protected_ .. | .interface_ | .incomplete => !fileElement
      | _ => true
  visit library.types.size root

/-- A path through an individually associated formal, plus the source
expression to interpret in the caller's region. -/
private structure Individual where
  path : List CST.Tree
  arrow : CST.Token
  value : CST.Tree
  deriving Inhabited

/-- Walk the formal in source order. Stop at each argument list so an
index expression containing a call does not introduce another dimension. -/
private partial def selectors (tree : CST.Tree) : List CST.Tree :=
  if tree.kind? == some .associationList then
    (View.children .association tree).flatMap View.nodes
  else match tree with
    | .token token =>
      if [.identifier, .extendedIdentifier].contains token.kind then
        [.node .expression [.node .name [tree]]]
      else []
    | .node _ children => children.flatMap selectors

/-- Group common prefixes before type checking. The aggregate resolver
then checks coverage and orders each dimension using its own direction. -/
private partial def groupedActual (items : List Individual) (origin : Origin) :
    AnalyzeM CST.Tree := do
  let mut groups : List (CST.Tree × List Individual) := []
  for item in items do
    let choice :: path := item.path | fail origin .typeMismatch "overlapping individual associations"
    let same := fun (group : CST.Tree × List Individual) =>
      group.1.tokens.map CST.Token.canonical == choice.tokens.map CST.Token.canonical
    if let some i := groups.findIdx? same then
      groups := groups.modify i fun (head, rest) => (head, {item with path} :: rest)
    else groups := (choice, [{item with path}]) :: groups
  let mut result := []
  for (choice, group) in groups do
    let item :: tail := group | fail origin .invalidCore "empty association group"
    let value ← if item.path.isEmpty && tail.isEmpty then pure item.value
      else do pure (CST.Tree.node .expression [← groupedActual group.reverse origin])
    result := CST.Tree.node .association [choice, .token item.arrow, value] :: result
  return .node .aggregate result

/-- A range attribute is parsed as a name until its prefix is resolved.
Only unwrap the outer name so an index containing a nested slice stays scalar. -/
partial def rangeAttribute? (tree : CST.Tree) : Option CST.Tree := do
  match tree.kind? with
  | some .attributeName =>
    let some attr := ((View.directTokens tree).dropWhile (·.text != "'"))[1]? | none
    guard (["range", "reverse_range"].contains attr.canonical)
    return tree
  | some .expression | some .name =>
    let [child] := View.nodes tree | none
    rangeAttribute? child
  | _ => none

/-- Reserve typed storage or a reference without introducing a VHDL
identifier. The dollar sign is illegal in a basic identifier. -/
private def internalObject (point : Names.Point) (origin : Origin) (kind : Names.DeclKind)
    (obj : Object) : AnalyzeM DeclId := do
  let env := (← lib).names
  let name := Names.Designator.identifier (.basic s!"$internal{env.declarations.size}")
  let (id, names) ← env.declare point.scope name kind origin
  modify fun state => {state with resolved := id :: state.resolved, library :=
    {state.library with names, bindings := state.library.bindings.push (some (.object obj))}}
  return id

mutual

/-- Resolve profiles before deciding which outer homographs are hidden. -/
private partial def visibleNames (point : Names.Point) (name : Names.Designator) :
    AnalyzeM (List DeclId) := do
  for id in ← (← lib).names.potentialCandidates point name do
    if (← declaration id).signature == .pending then discard (resolveDecl id)
  let library ← lib
  let ids ← library.names.lookup point name
  return library.names.preferExplicit ids

/-- Apply visibility to the alias spelling first. From here on calls and references
use the original declaration, even if its own spelling is hidden at the use site. -/
private partial def denotations (ids : List DeclId) : AnalyzeM (List DeclId) := do
  let targets ← ids.mapM fun id => do
    let d ← declaration id
    if d.kind != .alias_ && d.kind != .overloadAlias then return id
    match ← resolveDecl id with
    | .alias_ target => return target
    | .arrayAlias _ => return id
    | _ => fail d.origin .invalidCore "missing alias target"
  return targets.eraseDups

/-- The subprogram enclosing an expanded name can be one of several
visible overloads. Only a declaration owning an enclosing region is
eligible. A separately declared body owns its own local declarations. -/
private partial def enclosingPrefix (point : Names.Point) (ids : List DeclId) :
    AnalyzeM (Option DeclId) := do
  let env := (← lib).names
  let mut scope := some point.scope
  for _ in [:env.scopes.size] do
    let some current := scope | break
    let region := env.scopes[current.index]!
    if region.kind == .subprogram then
      if let some parent := region.parent then
        for id in env.scopes[parent.index]!.declarations do
          let d := env.declarations[id.index]!
          if d.memberScope == some current && (ids.contains id || d.completionOf.any ids.contains) then
            return some id
    scope := region.parent
  return none

private partial def resolvedNames (point : Names.Point) (tree : CST.Tree) : AnalyzeM (List DeclId) := do
  if tree.tokens.any (fun t => ![.identifier, .extendedIdentifier, .string, .character].contains t.kind && t.text != ".") then
    fail (← originAt point tree) .unsupported "expected a simple or package-selected name"
  let parts := tree.tokens.filterMap fun t => if t.text == "." then none else some (Names.Designator.ofToken t)
  let firstName :: rest := parts | fail (← originAt point tree) .unresolvedName "empty name"
  let mut candidates ← match (← get).formalRoot with
    | some (token, id) => if tree.tokens.head? == some token then pure [id] else visibleNames point firstName
    | none => visibleNames point firstName
  for name in rest do
    let headId ← match candidates with
      | [id] => pure id
      | _ => do
        let some id ← enclosingPrefix point candidates
          | fail (← originAt point tree) .unresolvedName "selected prefix is not unique"
        pure id
    let d ← declaration headId
    if [.variable, .sharedVariable, .parameter].contains d.kind then
      let .object obj ← resolveDecl headId | fail d.origin .typeMismatch "expected an object"
      let type := (← subtype obj.subtype).base
      let .protected_ .. ← shape type | fail d.origin .typeMismatch "prefix requires value-directed selection"
      let some owner := (← lib).types[type.index]!.declaration | fail d.origin .invalidCore "missing protected type"
      candidates ← (← lib).names.selectMember owner name
      continue
    if [.entity, .architecture, .label, .function_, .procedure, .configuration].contains d.kind then
      let env := (← lib).names
      let some members := d.memberScope | fail d.origin .typeMismatch "prefix has no declarative region"
      let mut current := point.scope
      let mut limit := point.before
      for _ in [:env.scopes.size] do
        if current == members then break
        let scope := env.scopes[current.index]!
        let some parent := scope.parent | fail d.origin .unresolvedName "expanded name outside its enclosing region"
        limit := min limit (scope.parentLimit.getD scope.parentBefore)
        current := parent
      candidates := (← env.selectMember headId name).filter fun id => env.declarations[id.index]!.ordinal < limit
      continue
    if d.kind != .library && d.kind != .package_ then fail d.origin .typeMismatch "prefix requires value-directed selection"
    unless (← lib).index.packageVisible headId point.scope do
      fail (← originAt point tree) .unresolvedName "cannot select members of an uninstantiated package"
    candidates ← (← lib).names.selectMember headId name
  if candidates.isEmpty then fail (← originAt point tree) .unresolvedName "unknown source declaration"
  -- An uninstantiated subprogram denotes itself only for recursion inside
  -- its own body. An instance binds that spelling to its fresh declaration.
  let targets ← (← denotations candidates).filterM fun id => do
    let d ← declaration id
    if d.kind != .subprogramTemplate then return true
    let env := (← lib).names
    let mut scope := some point.scope
    for _ in [:env.scopes.size] do
      let some current := scope | break
      if some current == d.memberScope then return true
      scope := env.scopes[current.index]!.parent
    return false
  if (← get).defaultPoint != some point then
    for target in targets do
      let d ← declaration target
      if d.kind != .constant then continue
      let library ← lib
      if library.names.scopes[d.scope.index]!.kind != .package_ then continue
      let some source := library.index.declarations.find? (·.declaration == target) | continue
      unless source.tree.kind? == some .constantDecl &&
          (View.child? .expression source.tree).isNone do continue
      -- A use outside the package sees the public constant. Inside its body
      -- an ordinary name after completion resolves to the full declaration.
      let mut current := some point.scope
      for _ in [:library.names.scopes.size] do
        let some scope := current | break
        if scope == d.scope then
          fail (← originAt point tree) .typeMismatch "premature use of a deferred constant"
        let region := library.names.scopes[scope.index]!
        if region.kind == .packageBody && region.declarations.any (fun id =>
            let full := library.names.declarations[id.index]!
            full.kind == .constant && full.name.key == d.name.key && full.ordinal < point.before) then
          break
        current := region.parent
  return targets

/-- Resolve a type actual at its caller's visibility point (§6.5.7.2).
A parenthesized name retains the parsed index and field constraints.
Flattening it to a token list would lose the distinction between the
type mark and each level of its element constraints. -/
private partial def genericSubtype (actual : Units.GenericActual) : AnalyzeM SubtypeId := do
  let tree ← match actual.tree with
    | .node .subtypeIndication _ => pure actual.tree
    | .node .expression [mark@(.node .name _)] => pure (.node .subtypeIndication [mark])
    | .node .name _ => pure (.node .subtypeIndication [actual.tree])
    | _ => fail (← originAt actual.point actual.tree) .typeMismatch "expected a subtype indication for a generic type"
  resolveSubtype actual.point tree

private partial def resolveDecl (id : DeclId) (allowIncomplete : Bool := false) : AnalyzeM Binding := do
  let state ← get
  if state.bindingsComplete then
    if let some value := state.library.bindings[id.index]?.join then return value
  if state.resolved.contains id then
    let some value := state.library.bindings[id.index]?.bind (fun x => x) | fail {} .invalidCore "missing analyzed binding"
    return value
  let d ← declaration id
  if state.busy.contains id then
    if allowIncomplete then
      if let some (.subtype sid) := state.library.bindings[id.index]?.bind (fun x => x) then return .subtype sid
    fail d.origin .cyclicDependency s!"cyclic type/initializer dependency at '{d.name.spelling}'"
  modify fun state => {state with busy := id :: state.busy}
  let binding ← match d.kind with
    | .type_ => resolveType id
    | .subtype_ =>
      let source ← site id
      let sid ← if let some actual := state.library.index.actuals.find? (·.declaration == id) then
          genericSubtype actual
        else resolveSubtype source.visibleAt (← View.required d.origin.source .subtypeIndication source.tree)
      let value ← subtype sid
      let inherited := if value.declaration.isSome then some sid else none
      let result ← addSubtype {value with declaration := some id, mark := none, inherited}
      -- Bootstrap knows the base type TIME. Bind the exact result subtype once
      -- the declaration in the embedded STANDARD package has been analyzed.
      if stdMember state.library id "standard" "delay_length" then
        for pkg in state.library.index.externalPackages do
          for member in ← state.library.names.selectMember pkg (.identifier (.basic "resolution_limit")) do
            if let some (.callable fn) := state.library.bindings[member.index]?.join then
              setBinding member (.callable {fn with result := some result})
      pure (Binding.subtype result)
    | .enumerationLiteral | .physicalUnit | .field =>
      let source ← site id
      let library ← lib
      let owner := library.index.declarations.find? fun candidate =>
        (library.names.declarations[candidate.declaration.index]?).any (fun owner =>
          owner.kind == .type_ && (owner.scope == d.scope || owner.memberScope == some d.scope)) &&
        (candidate.tree == source.tree || (candidate.tree.find .recordType).contains source.tree ||
          (candidate.tree.find .physicalType).contains source.tree)
      let some owner := owner | fail d.origin .invalidCore "implicit declaration has no owning type"
      let _ ← resolveDecl owner.declaration
      let some result := (← lib).bindings[id.index]?.bind (fun x => x) | fail d.origin .invalidCore "type did not bind its members"
      pure result
    | .function_ | .procedure | .subprogramTemplate =>
      if let some implicitOp := state.library.index.implicitOperators.find? (·.declaration == id) then
        resolveImplicit implicitOp
      else resolveCallable id
    | .alias_ | .overloadAlias => resolveAlias id d
    | .constant | .signal | .variable | .sharedVariable | .file | .generic_ | .port | .parameter | .loopParameter =>
      resolveObject id
    | _ => fail d.origin .unsupported s!"declaration kind is not a type, object, or callable: {repr d.kind}"
  setBinding id binding
  -- Nested type resolution can bind a member before this call returns.
  -- Insert only the new ID instead of deduplicating the entire library each time.
  modify fun state => {state with
    resolved := if state.resolved.contains id then state.resolved else id :: state.resolved
    busy := state.busy.filter (· != id)}
  return binding

/-- Resolve signature marks at the alias declaration. Absence of `return` selects
a procedure, whereas a function or literal requires an explicit result base type. -/
private partial def aliasProfile (point : Names.Point) (tree : CST.Tree) : AnalyzeM Names.Profile := do
  let types ← (View.children .name tree).mapM fun mark => do
    if !(mark.find .appliedName).isEmpty then
      fail (← originAt point mark) .typeMismatch "a signature requires a type mark without an inline constraint"
    let sid ← resolveSubtype point (.node .subtypeIndication [mark])
    return (← subtype sid).base
  if View.hasToken "return" tree then
    let some result := types.getLast? | fail (← originAt point tree) .typeMismatch "missing result type"
    return {parameters := types.dropLast, result := some result}
  return {parameters := types}

/-- Match a generic subprogram using the formal's parameter and result types.
The actual name can be overloaded at the call site. Only the matching profile
is visible under the formal name in the instance. -/
private partial def bindSubprogramActual (id : DeclId) (formal : Units.DeclarationSite)
    (actual : Units.GenericActual) : AnalyzeM Binding := do
  let d ← declaration id
  let mut parameters := []
  for group in View.children .parameterList formal.tree do
    for item in View.children .interfaceDecl group do
      let mark ← View.required d.origin.source .subtypeIndication item
      let sid ← resolveSubtype formal.visibleAt mark
      let ids ← View.required d.origin.source .identifierList item
      parameters := parameters ++ List.replicate (View.identifiers ids).length (← subtype sid).base
  let result ← if View.hasToken "function" formal.tree then do
      let mark ← View.required d.origin.source .name formal.tree
      let sid ← resolveSubtype formal.visibleAt (.node .subtypeIndication [mark])
      pure (some (← subtype sid).base)
    else pure none
  let profile : Names.Profile := {parameters, result}
  let mut viable := []
  for candidate in ← resolvedNames actual.point actual.tree do
    let .callable signature ← resolveDecl candidate | continue
    if (← declaration candidate).signature != .resolved profile then continue
    if result.isSome && !View.hasToken "impure" formal.tree && !signature.pure_ then continue
    viable := candidate :: viable
  let [target] := viable
    | if viable.isEmpty then fail d.origin .typeMismatch "no matching generic subprogram actual"
      else fail d.origin .ambiguous "ambiguous generic subprogram actual"
  let env ← (← lib).names.bindProfile id profile (some target)
  modifyLibrary fun library => {library with names := env}
  return .alias_ target

/-- An object alias changes the view of a name without allocating storage.
Bounds on scalar aliases must agree. Array dimensions may reverse direction. -/
private partial def objectAlias (target : Expr) (sid : SubtypeId) (origin : Origin) : AnalyzeM Binding := do
  let library ← lib
  let view ← subtype sid
  let actual ← subtype (target.subtype.getD (← first target.type))
  match view.constraint, actual.constraint with
  | .array ranges, .array source =>
    let mut bounds := []
    for requested in ranges, existing in source do
      if let some a := requested.bind (rangeLength library) then
        if let some b := existing.bind (rangeLength library) then
          unless a == b do fail origin .typeMismatch "alias length differs from its object"
      bounds := (requested.orElse fun _ => existing) :: bounds
    let result ← if ranges.any Option.isNone then
        addSubtype {view with constraint := .array bounds.reverse, declaration := none}
      else pure sid
    return .arrayAlias {target with subtype := some result, term := .arrayView result target, origin}
  | .scalar a, .scalar b =>
    if a.direction != b.direction || [(a.left,b.left), (a.right,b.right)].any (fun (x,y) =>
        (staticValue library x).any fun v => (staticValue library y).any (· != v)) then
      fail origin .typeMismatch "scalar alias bounds or direction differ from its object"
  | _, _ => pure ()
  return .arrayAlias {target with subtype := some sid, origin}

/-- Bind an alias once, requiring an exact signature match (§6.6.3). The alias
keeps its own scope and source location while sharing the selected entity. -/
private partial def resolveAlias (id : DeclId) (d : Names.Declaration) : AnalyzeM Binding := do
  let source ← site id
  if let some actual := (← lib).index.actuals.find? (·.declaration == id) then
    return ← bindSubprogramActual id source actual
  let name ← View.required d.origin.source .name source.tree
  let indication := View.child? .subtypeIndication source.tree
  if (View.child? .externalName name).isSome && indication.isSome then
    fail d.origin .typeMismatch "an external name already specifies its alias subtype"
  let mut selection := !(name.find .appliedName).isEmpty || !(name.find .externalName).isEmpty
  if !selection && indication.isNone && !(name.find .selectedName).isEmpty then
    let saved ← get
    try discard (resolvedNames source.visibleAt name)
    catch _ =>
      set saved
      selection := true
  if indication.isSome || selection then
    if d.kind == .overloadAlias then
      fail d.origin .typeMismatch "a nonobject alias cannot specify a subtype indication"
    let target ← resolveExpr source.visibleAt name
    let some root := denotedObject target | fail d.origin .typeMismatch "object alias requires an object name"
    unless staticName 1024 target && d.name.acceptsAlias (← declaration root).kind 0 do
      fail d.origin .typeMismatch "object alias requires a static name"
    let some mark := indication | return .arrayAlias target
    let sid ← resolveSubtype source.visibleAt mark
    let aliasType ← subtype sid
    unless target.type == aliasType.base do
      fail d.origin .typeMismatch "alias and object must have the same base type"
    if target.subtype == some sid && target.term == .reference root then return .alias_ root
    return ← objectAlias target sid d.origin
  let candidates ← resolvedNames source.visibleAt name
  if let some tree := View.child? .signature source.tree then
    let profile ← aliasProfile source.visibleAt tree
    let mut matchesProfile := []
    for candidate in candidates do
      -- A package-selected declaration can still have a pending profile.
      if (← declaration candidate).signature == .pending then discard (resolveDecl candidate)
      if (← declaration candidate).signature == .resolved profile then
        matchesProfile := candidate :: matchesProfile
    let origin := View.origin d.origin.source tree
    let [target] := matchesProfile
      | if matchesProfile.isEmpty then fail origin .typeMismatch "no declaration matches the alias signature"
        else fail origin .ambiguous "multiple declarations match the alias signature"
    unless d.name.acceptsAlias (← declaration target).kind profile.parameters.length do
      fail d.origin .typeMismatch "alias designator is incompatible with its target"
    let env ← (← lib).names.bindProfile id profile (some target)
    modifyLibrary fun library => {library with names := env}
    return .alias_ target
  let [target] := candidates | fail d.origin .ambiguous "alias target is not unique"
  let original ← declaration target
  if original.kind.overloadable then
    fail d.origin .typeMismatch "a subprogram or enumeration literal alias requires a signature"
  unless d.name.acceptsAlias original.kind 0 do
    fail d.origin .typeMismatch "alias designator is incompatible with its target"
  if let .arrayAlias view ← resolveDecl target then return .arrayAlias view
  return .alias_ target

private partial def resolveType (id : DeclId) : AnalyzeM Binding := do
  let d ← declaration id
  let source ← site id
  let some (.subtype sid) := (← lib).bindings[id.index]?.bind (fun x => x) | fail d.origin .invalidCore "nominal type was not reserved"
  let tid := (← subtype sid).base
  if source.tree.kind? == some .interfaceType then
    setShape tid .interface_
  else if (View.child? .protectedType source.tree).isSome then
    let some members := d.memberScope | fail d.origin .invalidCore "missing protected interface"
    let some implementation := (← lib).index.protectedBodies.lookup id
      | fail d.origin .invalidBinding "protected declaration requires a body"
    setShape tid (.protected_ members implementation)
  else if let some enumeration := View.child? .enumerationType source.tree then
    let literals := (View.directTokens enumeration).filterMap fun t =>
      if [.identifier, .extendedIdentifier, .character].contains t.kind then some (Names.Designator.ofToken t) else none
    setShape tid (.enumeration literals)
    -- The index records literals in source order. Collect them once, especially
    -- for CHARACTER, whose declaration contains all 256 literals.
    let library ← lib
    let members := library.index.declarations.toList.filter fun candidate =>
      (library.names.declarations[candidate.declaration.index]?).any (fun member =>
        member.kind == .enumerationLiteral && member.scope == d.scope) &&
      candidate.tree == source.tree
    unless members.length == literals.length do
      fail d.origin .invalidCore "enumeration member count differs from the declaration"
    for ((member, literal), position) in (members.zip literals).zipIdx do
      let decl ← declaration member.declaration
      unless literal.key == decl.name.key do
        fail decl.origin .invalidCore "enumeration members are out of declaration order"
      let env ← (← lib).names.bindProfile member.declaration {result := some tid}
      modifyLibrary fun library => {library with names := env}
      setBinding member.declaration (.enumeration tid position)
      modify fun state => {state with resolved := member.declaration :: state.resolved}
  else if let some array := View.child? .arrayType source.tree then
    let mut indices := []
    let mut ranges := []
    for index in View.nodes array do
      if index.kind? == some .subtypeIndication then continue
      let range := if index.kind? == some .expression then CST.Tree.node .range [index] else index
      if View.hasToken "<>" range then
        let sid ← resolveSubtype source.visibleAt (.node .subtypeIndication (View.nodes (← View.required d.origin.source .expression range)))
        if !discrete (← lib) (← subtype sid).base then fail d.origin .typeMismatch "array index type is not discrete"
        indices := indices ++ [sid]
        ranges := ranges ++ [none]
      else
        let range ← resolveRange source.visibleAt range none
        let base := if range.left.type == Builtin.universalInteger then Builtin.integer else range.left.type
        if !discrete (← lib) base then fail d.origin .typeMismatch "array index range is not discrete"
        let sid ← addSubtype {base, constraint := .scalar range}
        indices := indices ++ [sid]
        ranges := ranges ++ [some range]
    if indices.isEmpty then fail d.origin .unsupported "array index syntax is not implemented"
    let element ← resolveSubtype source.visibleAt (← View.required d.origin.source .subtypeIndication array)
    match ← shape (← subtype element).base with
    | .file _ | .protected_ .. | .incomplete => fail d.origin .typeMismatch "array element type must be complete and non-file or protected"
    | _ => pure ()
    setShape tid (.array indices element)
    setFirstConstraint tid (.array ranges)
  else if let some record := View.child? .recordType source.tree then
    let some fieldsScope := d.memberScope | fail d.origin .invalidCore "record has no field scope"
    let mut fields := []
    let mut group : List Identifier := []
    for child in View.nodes record do
      if child.kind? == some .identifierList then group := View.identifiers child
      else if child.kind? == some .subtypeIndication then
        let fieldType ← resolveSubtype source.visibleAt child
        if (← shape (← subtype fieldType).base) matches .file _ | .protected_ .. then
          fail d.origin .typeMismatch "a record cannot contain a file or protected object"
        for name in group do
          let env := (← lib).names
          let field ← env.lookupOne (env.point fieldsScope) (.identifier name)
          setBinding field (.object {subtype := fieldType, class_ := .field})
          modify fun state => {state with resolved := field :: state.resolved}
          fields := fields ++ [(field, fieldType)]
    setShape tid (.record fields)
  else if let some access := View.child? .accessType source.tree then
    let designated ← resolveSubtype source.visibleAt (← View.required d.origin.source .subtypeIndication access) true
    if (← shape (← subtype designated).base) matches .file _ | .protected_ .. then
      fail d.origin .typeMismatch "an access type cannot designate a file or protected object"
    setShape tid (.access designated)
  else if View.hasToken "file" source.tree then
    let mark ← View.required d.origin.source .name source.tree
    let element ← resolveSubtype source.visibleAt (.node .subtypeIndication [mark])
    let subject ← subtype element
    match subject.shape (← shape subject.base) with
    | .file _ | .access _ | .protected_ .. | .interface_ | .incomplete => fail d.origin .typeMismatch "invalid file element type"
    | .array dimensions child =>
      if dimensions.length != 1 then fail d.origin .typeMismatch "a file element array must be one-dimensional"
      unless fullyConstrained (← lib) child (fileElement := true) do
        fail d.origin .typeMismatch "an array file requires a fully constrained element subtype"
    | .record _ =>
      unless fullyConstrained (← lib) element (fileElement := true) do
        fail d.origin .typeMismatch "a record file requires fully constrained fields"
    | _ => pure ()
    if containsAccess (← lib) element then
      fail d.origin .typeMismatch "file elements may not contain access values"
    setShape tid (.file element)
  else if let some rangeType := View.child? .rangeType source.tree then
    let some rangeTree := (View.child? .range rangeType).orElse (fun _ => View.child? .expression rangeType)
      | fail d.origin .typeMismatch "missing range constraint"
    if let some physical := View.child? .physicalType rangeType then
      setShape tid (.physical [])
      let library ← lib
      let unitSites := library.index.declarations.toList.filter fun candidate =>
        (library.names.declarations[candidate.declaration.index]?).any (fun unit =>
          unit.kind == .physicalUnit && unit.scope == d.scope) && candidate.tree == physical
      let definitions := View.children .expression physical
      let mut units := []
      for (unit, position) in unitSites.zipIdx do
        let scale ← if position == 0 then pure (1 : Rat) else do
          let some tree := definitions[position-1]? | fail d.origin .invalidLiteral "missing unit definition"
          if tree.tokens.any (fun t => t.kind == .numeric && t.text.contains '.') then
            fail d.origin .invalidLiteral "a secondary unit requires an integer coefficient"
          let unitPoint := (← site unit.declaration).visibleAt
          let expr ← resolveExpr unitPoint tree (some sid)
          let some (.number value) := staticValue (← lib) expr | fail d.origin .invalidLiteral "physical unit must be locally static"
          if value ≤ 0 || value.den != 1 then fail d.origin .invalidLiteral "physical unit must be a positive integral multiple of the primary unit"
          pure value
        setBinding unit.declaration (.unit tid scale)
        modify fun state => {state with resolved := unit.declaration :: state.resolved}
        units := units ++ [PhysicalUnit.mk unit.declaration scale]
      setShape tid (.physical units)
      -- The generated STANDARD snapshot spells TIME bounds in fs. Only this
      -- predefined type can refer to its own primary unit in the range.
      let bounds ← if tid == Builtin.time then do
          let some primary := units.head? | fail d.origin .invalidCore "TIME has no primary unit"
          let fs ← declaration primary.declaration
          resolveRange {scope := fs.scope, before := fs.ordinal + 1} rangeTree (some tid)
        else resolveDefiningRange source.visibleAt rangeTree true
      if bounds.left.staticness != .local || bounds.right.staticness != .local then
        fail d.origin .typeMismatch "physical type bounds must be locally static"
      setFirstConstraint tid (.scalar bounds)
    else
      let preliminary ← resolveDefiningRange source.visibleAt rangeTree false
      if preliminary.left.staticness != .local || preliminary.right.staticness != .local then
        fail d.origin .typeMismatch "numeric type bounds must be locally static"
      let category := if preliminary.left.type == Builtin.universalReal || (← shape preliminary.left.type) == .real then TypeShape.real else .integer
      if !numeric (← lib) preliminary.left.type then fail d.origin .typeMismatch "numeric type bounds are not numeric"
      if tid != Builtin.universalInteger && tid != Builtin.universalReal then
        setShape tid category
      -- The decimal endpoint in the generated STANDARD source has only
      -- 15 significant digits. Use the actual finite representation limit.
      let bounds ← if category == .real && tid != Builtin.universalReal then do
          let endpoint := fun (e : Expr) => do
            let some (.number n) := staticValue (← lib) e
              | fail e.origin .invalidLiteral "invalid floating-point bound"
            let x ← if tid == Builtin.real then
                pure (if n < 0 then -Binary64.maximum else Binary64.maximum)
              else match Binary64.quantize n with
                | .ok value => pure value
                | .error msg => fail e.origin .invalidLiteral msg
            return numberExpr tid x e.origin
          pure {preliminary with left := ← endpoint preliminary.left, right := ← endpoint preliminary.right}
        else if category == .integer && tid != Builtin.universalInteger then do
          -- A named integer subtype used as a slice has the defining
          -- type as its index type, even when both literals are universal.
          let endpoint := fun (e : Expr) => do
            let some (.number n) := staticValue (← lib) e
              | fail e.origin .invalidLiteral "invalid integer bound"
            pure (numberExpr tid n e.origin)
          pure {preliminary with left := ← endpoint preliminary.left, right := ← endpoint preliminary.right}
        else pure preliminary
      setFirstConstraint tid (.scalar bounds)
  else if !View.hasToken "is" source.tree then
    fail d.origin .typeMismatch "incomplete type requires a full declaration"
  else fail d.origin .unsupported "unsupported type definition"
  return .subtype sid

/-- Resolve type-valued attributes without interpreting them as function calls. -/
private partial def typeAttribute (point : Names.Point) (tree : CST.Tree) : AnalyzeM SubtypeId := do
  let origin ← originAt point tree
  let some token := ((View.directTokens tree).dropWhile (·.text != "'"))[1]?
    | fail origin .typeMismatch "missing type attribute"
  let (base, sid) ← attributePrefix point tree
  let context ← subtype sid
  match token.canonical, base with
  | "base", .subtype _ => baseOf context.base
  | "subtype", .value _ => return sid
  | "element", _ =>
    let .array _ element := context.shape (← shape context.base) | fail origin .typeMismatch "ELEMENT requires an array"
    return element
  | _, _ => fail origin .typeMismatch "expected a type-valued attribute"

/-- An incomplete type becomes usable only after its full declaration. -/
private partial def typeMark (point : Names.Point) (head : CST.Tree) (allowIncomplete : Bool) :
    AnalyzeM SubtypeId := do
  let origin ← originAt point head
  if let some attr := View.child? .attributeName head then return ← typeAttribute point attr
  let [id] ← resolvedNames point head | fail origin .ambiguous "type mark is not unique"
  if (← declaration id).kind == .library then
    fail origin .typeMismatch "a library name cannot serve as a type mark"
  if !allowIncomplete then
    let definitions := (← lib).index.declarations.toList.filter (·.declaration == id)
    if let some full := definitions.find? (·.completion) then
      if point.before ≤ full.visibleAt.before then fail origin .typeMismatch "incomplete type requires completion before this use"
  let binding ← resolveDecl id allowIncomplete
  match binding with
    | .subtype sid => return sid
    | _ => fail origin .typeMismatch "name does not denote a type or subtype"

/-- Select one pure, unary resolver with an unconstrained array formal.
The return and array element types must both match the resolved type. -/
private partial def resolutionFunction (point : Names.Point) (resolver : CST.Tree)
    (target : TypeId) : AnalyzeM Resolution := do
  let origin ← originAt point resolver
  let candidates ← resolvedNames point resolver
  let mut eligible := []
  for id in candidates do
    if let .callable signature ← resolveDecl id then
      if signature.pure_ && signature.parameters.length == 1 then
        if let some result := signature.result then
          let parameter := signature.parameters[0]!
          if parameter.class_ == .constant && parameter.mode == .in_ && (← subtype result).base == target then
            if let .array [_] element ← shape (← subtype parameter.subtype).base then
              let openInput := match (← subtype parameter.subtype).constraint with | .array [none] => true | _ => false
              if openInput && (← subtype element).base == target then eligible := eligible ++ [id]
  let [id] := eligible | fail origin .typeMismatch "resolution indication requires one pure function on an unconstrained one-dimensional array of the base type"
  return .function_ id

/-- Descend through the declared element types, retaining field IDs so
record resolution does not depend on the written association order. -/
private partial def resolveIndication (point : Names.Point) (tree : CST.Tree)
    (target : TypeId) : AnalyzeM Resolution := do
  let origin ← originAt point tree
  if tree.kind? == some .name then return ← resolutionFunction point tree target
  let entries := View.children .association tree
  if entries.isEmpty then
    let .array _ element ← shape target | fail origin .typeMismatch "element resolution requires an array"
    let [nested] := View.nodes tree | fail origin .invalidCore "missing array element resolution"
    return .element (← resolveIndication point nested (← subtype element).base)
  let .record members ← shape target | fail origin .typeMismatch "field resolution requires a record"
  let mut fields := []
  for entry in entries do
    let [tag] := View.directTokens entry | fail origin .invalidCore "missing field designator"
    let [nested] := View.nodes entry | fail origin .invalidCore "missing field resolution"
    let name := Names.Designator.ofToken tag
    let some (field, sid) ← members.findM? (fun (id, _) => return (← declaration id).name.key == name.key)
      | fail (← originAt point entry) .unresolvedName s!"unknown resolution field '{name.spelling}'"
    if fields.any (fun pair : DeclId × Resolution => pair.1 == field) then
      fail (← originAt point entry) .duplicate s!"duplicate resolution for field '{name.spelling}'"
    fields := (field, ← resolveIndication point nested (← subtype sid).base) :: fields
  return .record fields.reverse

/-- Peel applications from the outside inward. Each parenthesized list
constrains one level of a composite subtype, in source order. -/
private partial def constraintParts (tree : CST.Tree) : CST.Tree × List CST.Tree := Id.run do
  let some applied := View.child? .appliedName tree | return (tree, [])
  let some args := View.child? .associationList applied | return (tree, [])
  let head := CST.Tree.node .name (applied.children.filter (·.kind? != some .associationList))
  let (mark, earlier) := constraintParts head
  return (mark, earlier ++ [args])

/-- An index constraint supplies one discrete range per dimension. Empty
ranges need no endpoint check against the index subtype. -/
private partial def indexConstraint (point : Names.Point) (indices : List SubtypeId)
    (args : CST.Tree) (origin : Origin) : AnalyzeM Constraint := do
  let actuals := View.children .association args
  if actuals.length != indices.length then fail origin .typeMismatch "wrong number of array index constraints"
  let mut ranges := []
  for (actual, dimension) in actuals.zip indices do
    let [range] := View.nodes actual | fail origin .typeMismatch "invalid array index constraint"
    let index ← subtype dimension
    let range ← resolveRange point range (some index.base)
    if let some length := rangeLength (← lib) range then
      if length > 0 then
        for bound in [range.left, range.right] do
          if let some value := staticValue (← lib) bound then
            if !valueFits (← lib) index value then
              fail origin .typeMismatch "array constraint exceeds its index subtype"
    ranges := some range :: ranges
  return .array ranges.reverse

/-- A field name belongs to the record, while its constraint expressions
use the enclosing lexical scope. Preserve the declaration order of fields. -/
private partial def recordConstraint (point : Names.Point) (fields : List (DeclId × SubtypeId))
    (args : CST.Tree) (origin : Origin) : AnalyzeM Constraint := do
  let mut changes : List (DeclId × SubtypeId) := []
  for actual in View.children .association args do
    let [expr] := View.nodes actual | fail origin .typeMismatch "expected a record element constraint"
    let some name := View.child? .name expr | fail origin .typeMismatch "expected a record element name"
    let (mark, parts) := constraintParts name
    let [token] := mark.tokens | fail origin .typeMismatch "expected a simple field name"
    let key := (Names.Designator.ofToken token).key
    let some (field, sid) ← fields.findM? (fun (id, _) => return (← declaration id).name.key == key)
      | fail origin .unresolvedName "unknown record field in subtype constraint"
    if changes.any (·.1 == field) then fail origin .duplicate "duplicate record field constraint"
    if parts.isEmpty then fail origin .typeMismatch "missing record field constraint"
    let child ← constrainComposite point (← subtype sid) parts (← originAt point actual)
    changes := (field, ← addSubtype {child with declaration := none, mark := some sid}) :: changes
  return .record (fields.map fun (id, sid) => (id, (changes.lookup id).getD sid))

/-- Apply a constraint to the current subtype. Only array element constraints
continue past the first list. OPEN retains the existing outer bounds. -/
private partial def constrainComposite (point : Names.Point) (parent : Subtype)
    (parts : List CST.Tree) (origin : Origin) : AnalyzeM Subtype := do
  let args :: rest := parts | return parent
  match parent.shape (← shape parent.base) with
  | .array indices child =>
    let openIndex := args.tokens.map (·.canonical) == ["(", "open", ")"]
    let constraint ← if openIndex then pure parent.constraint else do
      if let .array prior := parent.constraint then
        if prior.any Option.isSome then fail origin .typeMismatch "array is already constrained"
      indexConstraint point indices args origin
    if rest.isEmpty then return {parent with constraint}
    let inner ← constrainComposite point (← subtype child) rest origin
    let element ← addSubtype {inner with declaration := none, mark := some child}
    return {parent with constraint, element := some element}
  | .record fields =>
    unless rest.isEmpty do fail origin .typeMismatch "unexpected constraint after record constraint"
    return {parent with constraint := ← recordConstraint point fields args origin}
  | .access sid =>
    let target := parent.designated.getD sid
    let designatedType ← subtype target
    unless (← shape designatedType.base) matches .array .. | .record .. do
      fail origin .typeMismatch "constraint requires a designated array or record"
    let inner ← constrainComposite point designatedType parts origin
    let designated ← addSubtype {inner with declaration := none, mark := some target}
    return {parent with designated := some designated}
  | _ => fail origin .typeMismatch "element constraint requires an array or record"

/-- Resolve a subtype in its lexical context, retaining constraints and resolution. -/
private partial def resolveSubtype (point : Names.Point) (tree : CST.Tree) (allowIncomplete : Bool := false) : AnalyzeM SubtypeId := do
  let origin ← originAt point tree
  let marks := View.nodes tree |>.filter fun t =>
    t.kind? == some .name || t.kind? == some .elementResolution
  let mark ← match marks with
    | [mark] => pure mark
    | [_, mark] => pure mark
    | _ => fail origin .unsupported "expected one subtype mark"
  let (head, parts) := constraintParts mark
  let baseId ← typeMark point head allowIncomplete
  let parent ← subtype baseId
  if marks.length > 1 then
    if (← shape parent.base) matches .access _ | .file _ | .protected_ .. then
      fail origin .typeMismatch "access, file and protected types cannot be resolved"
  let constrained ← constrainComposite point parent parts origin
  let mut constraint := constrained.constraint
  let rangeConstraint := (View.child? .range tree).orElse (fun _ => if View.hasToken "range" tree then some tree else none)
  if let some range := rangeConstraint then
    if !scalar (← lib) parent.base then fail origin .typeMismatch "scalar range constraint applied to composite type"
    let range ← resolveRange point range (some parent.base)
    for bound in [range.left, range.right] do
      if let some value := staticValue (← lib) bound then
        if !valueFits (← lib) parent value then fail origin .typeMismatch "subtype range exceeds its parent subtype"
    constraint := .scalar range
  let resolution ← match marks with
    | [resolver, _] => do pure (some (← resolveIndication point resolver parent.base))
    | _ => pure parent.resolution
  let result := {constrained with constraint, resolution}
  if result == parent then return baseId
  return ← addSubtype {result with declaration := none, mark := some baseId}

/-- Selections use the constraints of the prefix object even when other
objects of the same nominal type have different bounds. -/
private partial def objectShape (expr : Expr) : AnalyzeM TypeShape := do
  let base ← shape expr.type
  let some sid := expr.subtype | return base
  return (← subtype sid).shape base

/-- Resolve an attribute prefix without flattening a selected object name.
Package members and type marks use declaration lookup. For a record
field the prefix expression determines the field and its own subtype. -/
private partial def attributePrefix (point : Names.Point) (tree : CST.Tree) :
    AnalyzeM (AttributePrefix × SubtypeId) := do
  let origin ← originAt point tree
  let parts := tree.children.takeWhile fun
    | .token t => t.text != "'"
    | _ => true
  let head := CST.Tree.node .name parts
  if let some attr := View.child? .attributeName head then
    let designator := ((View.directTokens attr).dropWhile (·.text != "'"))[1]?
    if designator.any (fun token => implicitSignalName token.canonical) then
      let value ← resolveExpr point head
      let some sid := value.subtype | fail origin .typeMismatch "implicit signal has no subtype"
      return (.value value, sid)
    let sid ← typeAttribute point attr
    return (.subtype sid, sid)
  let saved ← get
  let candidates ← try resolvedNames point head catch errors =>
    unless parts.any (fun child => [.selectedName, .appliedName, .externalName].any (child.kind? == some ·)) do
      throw errors
    set saved
    let field ← resolveExpr point head
    unless (denotedObject field).isSome || designatesVariable field || isImplicitSignal field do
      fail origin .typeMismatch "attribute prefix must denote an object"
    let some sid := field.subtype | fail origin .typeMismatch "attribute prefix has no subtype"
    return (.value field, sid)
  let [id] := candidates | fail origin .ambiguous "attribute prefix is not unique"
  match ← resolveDecl id with
  | .subtype sid => return (.subtype sid, sid)
  | .arrayAlias view => return (.value view, view.subtype.getD (← first view.type))
  | .object obj =>
    let value : Expr := {
      type := (← subtype obj.subtype).base, subtype := some obj.subtype,
      term := .reference id, origin}
    if let .access designated ← shape value.type then
      let base := (← subtype designated).base
      return (.value {type := base, subtype := some designated, term := .dereference value, origin}, designated)
    return (.value value, obj.subtype)
  | _ => fail origin .typeMismatch "attribute prefix must be an object or subtype"

/-- The two bounds of a numeric type definition can have distinct
nominal types in the same numeric class. Ordinary subtype constraints
still require the declared type. Freeze only locally static bounds. -/
private partial def resolveDefiningRange (point : Names.Point) (tree : CST.Tree)
    (physical : Bool) : AnalyzeM DiscreteRange := do
  let [lo, hi] := View.children .expression tree | do
    -- §5.2.1 requires a range here. A subtype mark alone is only a discrete range.
    if (rangeAttribute? tree).isNone then
      fail (← originAt point tree) .typeMismatch "expected TO, DOWNTO or a range attribute"
    let range ← resolveRange point tree none
    if physical && !(← integralType range.left.type) then
      fail range.left.origin .typeMismatch "physical range requires integer bounds"
    return range
  let left ← resolveExpr point lo
  let right ← resolveExpr point hi
  let integer ← integralType left.type
  unless (← numericType left.type) && (← numericType right.type) &&
      integer == (← integralType right.type) && (!physical || integer) do
    fail right.origin .typeMismatch "range bounds must have the same numeric class"
  unless left.staticness == .local && right.staticness == .local do
    fail left.origin .typeMismatch "numeric type bounds must be locally static"
  let mut result := {left, right, direction := if View.hasToken "downto" tree then .downto else .to : DiscreteRange}
  if left.type != right.type then
    let target := if integer then Builtin.universalInteger else Builtin.universalReal
    let freeze := fun (e : Expr) => do
      let some (.number n) := staticValue (← lib) e
        | fail e.origin .typeMismatch "numeric type bounds must be locally static"
      pure (numberExpr target n e.origin)
    result := {result with left := ← freeze left, right := ← freeze right}
  return result

private partial def resolveRange (point : Names.Point) (tree : CST.Tree) (expected : Option TypeId) : AnalyzeM DiscreteRange := do
  let origin ← originAt point tree
  -- An explicit subtype indication such as INTEGER RANGE 7 DOWNTO 2
  -- nests its bounds inside the outer range node.
  if tree.kind? == some .range then
    let nested := (View.child? .range tree).orElse fun _ =>
      if View.hasToken "range" tree then (View.children .expression tree)[1]? else none
    if let some bounds := nested then
      let some mark := (View.children .expression tree).head? | fail origin .typeMismatch "missing range mark"
      let sid ← resolveSubtype point (.node .subtypeIndication (View.nodes mark))
      let index ← subtype sid
      if expected.any (· != index.base) then fail origin .typeMismatch "incompatible discrete range subtype"
      let range ← resolveRange point bounds (some index.base)
      if let some length := rangeLength (← lib) range then
        if length > 0 then
          for bound in [range.left, range.right] do
            if let some value := staticValue (← lib) bound then
              unless valueFits (← lib) index value do
                fail origin .typeMismatch "discrete range exceeds its subtype"
      return range
  let exprs := if tree.kind? == some .expression then [tree] else View.children .expression tree
  if exprs.length != 2 then
    let [expression] := exprs | fail origin .unsupported "range requires bounds, a subtype, or a range attribute"
    if let some attrTree := rangeAttribute? expression then
      let tokens := View.directTokens attrTree
      let attributeTokens := tokens.dropWhile (·.text != "'") |>.drop 1
      let name := attributeTokens.head?.map (·.canonical) |>.getD ""
      let (base, sid) ← attributePrefix point attrTree
      let context ← subtype sid
      let range ← match context.constraint with
        | .array ranges =>
          let dimensions := (View.child? .associationList attrTree).map (View.children .association) |>.getD []
          let dimension ← match dimensions with
            | [] => pure 0
            | [tree] =>
              let value ← resolveExpr point tree (some (← first Builtin.integer))
              let some n := staticValue (← lib) value >>= rank? | fail origin .typeMismatch "range dimension must be locally static"
              if n ≤ 0 then fail origin .typeMismatch "range dimension must be positive"
              pure (n.toNat-1)
            | _ => fail origin .typeMismatch "range attribute has too many dimensions"
          if let some (some range) := ranges[dimension]? then pure range
          else do
            let .value base := base | fail origin .typeMismatch "unconstrained subtype has no bounds"
            let id ← match denotedObject base with
              | some key => do
                let .object obj ← resolveDecl key | fail origin .invalidCore "expected a range prefix object"
                pure (if obj.class_ == .parameter then some key else none)
              | none => pure none
            let .array indices _ ← shape context.base | fail origin .invalidCore "expected an array"
            let some index := indices[dimension]? | fail origin .typeMismatch "array dimension out of range"
            let type := (← subtype index).base
            let args := [numberExpr Builtin.integer (Rat.ofInt (dimension + 1 : Nat)) origin]
            let bound := fun attr => ({
              type, term := .attribute_ (.value base) attr args, staticness := .dynamic, origin } : Expr)
            pure {
              left := bound "left", right := bound "right", direction := .to,
              directionOf := id, dimension
              ascending := if id.isNone then some {(bound "ascending") with type := Builtin.boolean} else none}
        | _ => fail origin .typeMismatch "range attribute requires an array prefix"
      let range ← if expected == some Builtin.integer && range.left.type == Builtin.universalInteger then do
          let convert := fun (e : Expr) => {e with type := Builtin.integer, term := .convert Builtin.integer e}
          pure {range with left := convert range.left, right := convert range.right}
        else pure range
      if expected.any (· != range.left.type) then fail origin .typeMismatch "range has a different nominal bound type"
      return if name == "reverse_range" then {range with left := range.right, right := range.left, direction := if range.direction == .to then .downto else .to} else range
    if (View.child? .name expression).isNone then
      fail origin .typeMismatch "expected a discrete range or a subtype name"
    let sid ← resolveSubtype point (.node .subtypeIndication (View.nodes expression))
    let context ← subtype sid
    if expected.any (· != context.base) then fail origin .typeMismatch "incompatible discrete range subtype"
    return ← match context.constraint with
    | .scalar range => pure range
    | .none =>
      let .enumeration literals ← shape context.base | fail origin .typeMismatch "range subtype must be discrete and constrained"
      pure {
        left := {type := context.base, term := .literal (.enumeration 0), staticness := .local, origin}
        right := {type := context.base, term := .literal (.enumeration (literals.length-1)), staticness := .local, origin}
        direction := Direction.to}
    | _ => fail origin .typeMismatch "range subtype must be discrete"
  let expectedSid ← expected.mapM first
  -- Each bound can be ambiguous by itself. Use both expressions to
  -- select a common type, keeping only the chosen interpretation's state.
  let saved ← get
  let (left, right) ← try
    let left ← resolveExpr point exprs[0]! expectedSid
    let right ← resolveExpr point exprs[1]! expectedSid
    pure (left, right)
  catch errors =>
    if expectedSid.isSome || !errors.any (·.code == .ambiguous) then throw errors
    set saved
    let mut candidates := []
    for bound in exprs do
      let ids ← try resolvedNames point bound catch _ => pure []
      for id in ids do
        match ← resolveDecl id with
        | .enumeration type _ | .unit type _ => candidates := type :: candidates
        | .object obj => candidates := (← subtype obj.subtype).base :: candidates
        | .callable signature =>
          if let some result := signature.result then
            candidates := (← subtype result).base :: candidates
        | _ => pure ()
    let base ← get
    let mut matches_ := []
    for type in candidates.eraseDups do
      set base
      try
        let sid ← first type
        let left ← resolveExpr point exprs[0]! (some sid)
        let right ← resolveExpr point exprs[1]! (some sid)
        matches_ := (left, right, ← get) :: matches_
      catch _ => pure ()
    let [(left, right, selected)] := matches_ | throw errors
    set selected
    pure (left, right)
  let target := if left.type == Builtin.universalInteger || left.type == Builtin.universalReal then right.type else left.type
  let target := if target == Builtin.universalInteger && (left.type == Builtin.universalReal || right.type == Builtin.universalReal) then Builtin.universalReal else target
  let left ← if left.type != target then resolveExpr point exprs[0]! (some (← first target)) else pure left
  let right ← if right.type != target then resolveExpr point exprs[1]! (some (← first target)) else pure right
  if left.type != right.type then fail origin .typeMismatch "range bounds have different nominal types"
  return {left, right, direction := if View.hasToken "downto" tree then .downto else .to}

/-- Loop parameters derive their subtype from the range. Other objects have a subtype indication. -/
private partial def objectSubtype (d : Names.Declaration) (source : Units.DeclarationSite) :
    AnalyzeM SubtypeId := do
  if d.kind == .loopParameter then
    let range ← resolveRange source.visibleAt ((View.child? .range source.tree).getD source.tree) none
    let base := if range.left.type == Builtin.universalInteger then Builtin.integer else range.left.type
    if !discrete (← lib) base then fail d.origin .typeMismatch "loop parameter range must be discrete"
    addSubtype {base, constraint := .scalar range}
  else resolveSubtype source.visibleAt (← View.required d.origin.source .subtypeIndication source.tree)

/-- Recover a predefined subtype by identity even when a local declaration hides its name. -/
private partial def standardSubtype (name : String) : AnalyzeM SubtypeId := do
  let library ← lib
  let (_, pkg) ← library.index.standardDeclarations
  let [id] ← library.names.selectMember pkg (.identifier (.basic name))
    | fail {} .invalidCore s!"missing STANDARD.{name}"
  let .subtype sid ← resolveDecl id | fail {} .invalidCore s!"invalid STANDARD.{name}"
  return sid

/-- An external name without an explicit mode opens for reading. A bare
declaration creates a closed file that can later be passed to FILE_OPEN. -/
private partial def fileOpening (d : Names.Declaration) (source : Units.DeclarationSite) :
    AnalyzeM (Option FileOpening) := do
  if View.hasToken ":=" source.tree then fail d.origin .typeMismatch "file declarations use IS for external names"
  let args := View.children .expression source.tree
  let some externalName := args.getLast? | return none
  let sid ← standardSubtype "file_open_kind"
  let mode ← match args.dropLast with
    | [] => pure ({
        type := (← subtype sid).base, subtype := some sid, term := .literal (.enumeration 0),
        staticness := .local, origin := d.origin} : Expr)
    | [mode] => resolveExpr source.visibleAt mode (some sid)
    | _ => fail d.origin .invalidCore "malformed file declaration"
  let name ← resolveExpr source.visibleAt externalName (some (← first Builtin.string))
  return some {mode, name}

/-- Look up a deferred constant in its package body so private helpers remain visible there. -/
private partial def deferredValue (d : Names.Declaration) (source : Units.DeclarationSite) (sid : SubtypeId) :
    AnalyzeM (Option Expr) := do
  let mut initial := none
  let library ← lib
  let env := library.names
  if env.scopes[d.scope.index]!.kind != .package_ then
    fail d.origin .typeMismatch "a deferred constant must be declared in a package"
  for region in library.index.regions do
    let body := env.scopes[region.scope.index]!
    if library.index.packageSpecification? region.scope != some d.scope then continue
    for candidate in body.declarations do
      let full ← declaration candidate
      if full.name.key != d.name.key || full.kind != .constant then continue
      let declared ← View.required d.origin.source .subtypeIndication source.tree
      let definition ← View.required full.origin.source .subtypeIndication (← site candidate).tree
      unless Conformance.indications env source (← site candidate) declared definition do
        fail full.origin .typeMismatch "deferred constant subtypes must lexically conform"
      let .object value ← resolveDecl candidate
        | fail full.origin .invalidCore "constant completion has no value"
      if (← subtype value.subtype).base != (← subtype sid).base then
        fail full.origin .typeMismatch "deferred constant has a different completion type"
      if initial.isSome then fail full.origin .duplicate "multiple completions of a deferred constant"
      modifyLibrary fun lib => {lib with
        constantCompletions := (candidate, source.declaration) :: lib.constantCompletions}
      initial := value.initial
  return initial

/-- Apply the embedded package initializers and complete deferred constants. -/
private partial def constantValue (d : Names.Declaration) (source : Units.DeclarationSite) (sid : SubtypeId)
    (value : Option Expr) :
    AnalyzeM Expr := do
  let mut initial := value
  if (← lib).mathRealScope == some d.scope &&
      (← subtype sid).base == Builtin.real then
    -- The decimal expansions of MATH_2_PI and twice MATH_PI differ
    -- in their final digit. Round at declaration time so principal
    -- angles and elementary functions use the same REAL precision.
    let some expr := initial | fail d.origin .invalidCore "missing MATH_REAL constant"
    let some (.number x) := staticValue (← lib) expr | fail d.origin .invalidCore "invalid MATH_REAL constant"
    let .ok rounded := Floating.realValue x | fail d.origin .invalidCore "MATH_REAL constant out of range"
    initial := some (numberExpr Builtin.real rounded expr.origin)
  if initial.isNone && d.name.key == "id:fphdlsynth_or_real" &&
      (← lib).floatScopes.contains d.scope then
    -- The native body has no separate region. Keep its one deferred
    -- constant tied to the initializer in the embedded VHDL source.
    let [full] := (Standard.IEEE.floatGenericPkgBody.find .constantDecl).filter fun t =>
        t.tokens[1]?.any (·.canonical == "fphdlsynth_or_real")
      | fail d.origin .invalidCore "missing FLOAT_GENERIC_PKG implementation flag"
    let expr ← View.required d.origin.source .expression full
    initial := some (← resolveExpr source.visibleAt expr (some sid))
  if let some expr := initial then return expr
  let some expr ← deferredValue d source sid
    | fail d.origin .unsupported "missing full declaration of deferred constant"
  return expr

/-- Resolve the actual or default expression at its original visibility point. -/
private partial def objectInitializer (id : DeclId) (d : Names.Declaration) (source : Units.DeclarationSite) (sid : SubtypeId)
    (class_ : ObjectClass) :
    AnalyzeM (Option Expr) := do
  if d.kind == .loopParameter || class_ == .file then return none
  if let some actual := (← lib).index.actuals.find? (·.declaration == id) then
    return some (← resolveExpr actual.point actual.tree (some sid))
  let some tree := View.child? .expression source.tree | return none
  let saved := (← get).defaultPoint
  if [.generic_, .port, .parameter].contains d.kind then
    modify fun state => {state with defaultPoint := some source.visibleAt}
  let value ← resolveExpr source.visibleAt tree (some sid)
  modify fun state => {state with defaultPoint := saved}
  return some value

/-- Check the declared interface class and derive the implicit class of a formal parameter. -/
private partial def parameterClassOf (d : Names.Declaration) (source : Units.DeclarationSite) :
    AnalyzeM (Option ObjectClass) := do
  if d.kind == .generic_ then
    if ["signal", "variable", "file", "out", "inout", "buffer", "linkage"].any
        (fun token => View.hasToken token source.tree) then
      fail d.origin .typeMismatch "an object generic must be a constant of mode in"
  if d.kind == .port then
    if ["constant", "variable", "file"].any (fun token => View.hasToken token source.tree) then
      fail d.origin .typeMismatch "a port must be a signal"
  if d.kind == .parameter then
    if View.hasToken "constant" source.tree && ["out", "inout", "buffer", "linkage"].any (fun mode => View.hasToken mode source.tree) then
      fail d.origin .typeMismatch "constant formal parameters must have mode in"
    if View.hasToken "file" source.tree && ["in", "out", "inout", "buffer", "linkage"].any (fun mode => View.hasToken mode source.tree) then
      fail d.origin .typeMismatch "file formal parameters do not take an explicit mode"
  if d.kind != .parameter then return none
  if View.hasToken "signal" source.tree then return some .signal
  if View.hasToken "file" source.tree then return some .file
  if ["variable", "out", "inout"].any (fun token => View.hasToken token source.tree) then
    return some .variable
  return some .constant

/-- Shared variables have protected type. Neither local nor shared objects
can be initialized by copying another receiver or recursively contain themselves. -/
private partial def checkProtectedObject (d : Names.Declaration) (sid : SubtypeId)
    (effectiveClass : ObjectClass) (initial : Option Expr) : AnalyzeM Unit := do
  let protectedType := (← shape (← subtype sid).base) matches .protected_ ..
  if protectedType && d.kind != .parameter then
    let library ← lib
    let owner := library.types[(← subtype sid).base.index]!.declaration
    if let some scope := owner.bind (library.index.protectedBodies.lookup ·) then
      let mut current := some d.scope
      for _ in [:library.names.scopes.size] do
        let some parent := current | break
        if parent == scope then fail d.origin .typeMismatch "recursive protected object declaration"
        current := library.names.scopes[parent.index]!.parent
  if d.kind == .sharedVariable && !protectedType then
    fail d.origin .typeMismatch "a shared variable requires a protected type"
  if protectedType && (effectiveClass != .variable || initial.isSome) then
    fail d.origin .typeMismatch "a protected object requires a variable without an initializer"

/-- Check access and file restrictions before attaching the mode and signal kind. -/
private partial def checkedObject (d : Names.Declaration) (source : Units.DeclarationSite) (sid : SubtypeId)
    (class_ : ObjectClass) (initial : Option Expr) :
    AnalyzeM Binding := do
  let parameterClass ← parameterClassOf d source
  let effectiveClass := parameterClass.getD class_
  if [.signal, .generic_, .constant].contains effectiveClass && containsAccess (← lib) sid then
    fail d.origin .typeMismatch "signals and constants cannot have an access subelement"
  let fileType := (← shape (← subtype sid).base).matchesFile
  if effectiveClass != .file && fileType then fail d.origin .typeMismatch "file type requires a file object"
  if effectiveClass == .file && !fileType then fail d.origin .typeMismatch "file object requires a file type"
  let mode := if View.hasToken "out" source.tree then PortMode.out
    else if View.hasToken "inout" source.tree then .inout
    else if View.hasToken "buffer" source.tree then .buffer
    else if View.hasToken "linkage" source.tree then .linkage else .in_
  if d.kind == .parameter && initial.isSome &&
      (mode != .in_ || ![ObjectClass.constant, .variable].contains effectiveClass) then
    fail d.origin .typeMismatch "only input constants and variables can have parameter defaults"
  let signalKind := if View.hasToken "bus" source.tree then SignalKind.bus
    else if View.hasToken "register" source.tree then .register
    else .ordinary
  if signalKind.guarded && effectiveClass != .signal then
    fail d.origin .typeMismatch "a signal kind requires a signal declaration"
  let opening ← if class_ == .file then fileOpening d source else pure none
  checkProtectedObject d sid effectiveClass initial
  return .object {subtype := sid, class_, mode, initial, parameterClass, signalKind, opening}

/-- Resolve an object declaration, preserving an array constant’s actual bounds. -/
private partial def resolveObject (id : DeclId) :
    AnalyzeM Binding := do
  let d ← declaration id
  let source ← site id
  if d.kind == .signal && source.tree.kind? == some .blockStmt then
    return .object {subtype := (← first Builtin.boolean), class_ := .signal, signalKind := .implicitGuard}
  if View.hasToken "linkage" source.tree && d.kind != .port then
    fail d.origin .typeMismatch "linkage mode requires a port"
  let mut sid ← objectSubtype d source
  let class_ := match d.kind with
    | .constant => ObjectClass.constant | .generic_ => .generic_ | .signal | .port => .signal
    | .file => .file | .parameter => .parameter | .loopParameter => .loopParameter | _ => .variable
  if [Names.DeclKind.signal, .variable, .sharedVariable].contains d.kind then
    unless fullyConstrained (← lib) sid do
      fail d.origin .typeMismatch "signal or variable requires a fully constrained subtype"
  let mut initial ← objectInitializer id d source sid class_
  if class_ == .constant then
    let expr ← constantValue d source sid initial
    initial := some expr
    if let some actual := expr.subtype then
      if let .array _ _ ← shape expr.type then sid := actual
  return ← checkedObject d source sid class_ initial

private partial def resolveCallable (id : DeclId) : AnalyzeM Binding := do
  let d ← declaration id
  let source ← site id
  let some region := d.memberScope | fail d.origin .invalidCore "subprogram has no parameter region"
  let library ← lib
  let function := d.kind == .function_ ||
    (d.kind == .subprogramTemplate && View.hasToken "function" source.tree)
  let params := (library.names.scopes[region.index]!).declarations.filter fun id => (library.names.declarations[id.index]?).any (·.kind == .parameter)
  let mut parameters := []
  for param in params do
    let .object object ← resolveDecl param | fail d.origin .invalidCore "formal is not an object"
    let parameter : Formal := {
      declaration := some param, name := some (← declaration param).name, subtype := object.subtype,
      class_ := object.parameterClass.getD .constant, mode := object.mode, defaultValue := object.initial}
    if function && (parameter.mode != .in_ || parameter.class_ == .variable) then fail d.origin .typeMismatch "function formals must have mode in"
    parameters := parameters ++ [parameter]
  let result ← if !function then pure none else do
    let resultTree ← if source.tree.kind? == some .interfaceSubprogram then do
        let mark ← View.required d.origin.source .name source.tree
        pure (CST.Tree.node .subtypeIndication [mark])
      else View.required d.origin.source .subtypeIndication source.tree
    -- Generic bindings precede the parameter declarations and result mark.
    let actuals := library.index.actuals.filterMap fun actual =>
      library.names.declarations[actual.declaration.index]?.filter (·.scope == region)
    let point := if d.kind == .subprogramTemplate then
        let before := params.head?.map (fun p => library.names.declarations[p.index]!.ordinal)
        let regionInfo := library.names.scopes[region.index]!
        let lastGeneric := regionInfo.declarations.filterMap fun i =>
          let decl := library.names.declarations[i.index]!
          if decl.kind == .generic_ || library.index.declarations.any (fun site =>
              site.declaration == i && [some .interfaceType, some .interfaceSubprogram,
                some .interfacePackage].contains site.tree.kind?) then some decl.ordinal else none
        let limit := (lastGeneric.getLast?.map (· + 1)).getD regionInfo.parentBefore
        {scope := region, before := before.getD limit}
      else match actuals.back? with
        | some last => {scope := region, before := last.ordinal + 1}
        | none => source.visibleAt
    pure (some (← resolveSubtype point resultTree))
  if let some sid := result then
    if (← shape (← subtype sid).base) matches .file _ | .protected_ .. then
      fail d.origin .typeMismatch "function cannot return a file or protected object"
  if library.names.scopes[d.scope.index]!.kind == .protected_ &&
      !library.index.protectedBodies.any (·.2 == d.scope) then
    if parameters.any (fun p => p.class_ == .file || containsAccess library p.subtype) ||
        result.any (containsAccess library) then
      fail d.origin .typeMismatch "public protected methods cannot expose file or access values"
  if let .operatorSymbol _ := d.name then
    unless d.name.acceptsAlias (if function then .function_ else .procedure) parameters.length do
      fail d.origin .typeMismatch "invalid operator symbol or parameter count"
  let primitive := if (library.logicScope == some d.scope || library.numericScope == some d.scope ||
      library.numericBitScope == some d.scope || library.fixedScopes.contains d.scope ||
      library.floatScopes.contains d.scope || library.mathRealScope == some d.scope) && d.kind == .function_ then
      match d.name with
      | .operatorSymbol op => some op
      | .identifier name => some name.key
      | _ => none
    else none
  let signature : Callable := {
    parameters, result, primitive, pure_ := function && !View.hasToken "impure" source.tree && !isNow library id}
  bindProfile id signature
  let some binding := (← lib).bindings[id.index]?.bind (fun x => x) | fail d.origin .invalidCore "signature binding disappeared"
  return binding

/-- Section 5.5.2 assigns an OUT length only to READ on open arrays.
All other operands retain the element subtype named in the file type. -/
private partial def fileParameters (op : Units.ImplicitOperator) (owner element : SubtypeId) :
    AnalyzeM (List Formal) := do
  let formal (name : String) (sid : SubtypeId) (cls := ObjectClass.constant) (mode := PortMode.in_) :
      Formal := {name := some (.identifier (.basic name)), subtype := sid, class_ := cls, mode}
  let file := formal "f" owner .file
  match op.operator with
  | "file_open" =>
    let mode ← standardSubtype "file_open_kind"
    let defaultValue : Expr := {
      type := (← subtype mode).base, subtype := some mode,
      term := .literal (.enumeration 0), staticness := .local}
    let args := [file, formal "external_name" (← first Builtin.string),
      {formal "open_kind" mode with defaultValue := some defaultValue}]
    if op.arity == 3 then return args
    return formal "status" (← standardSubtype "file_open_status") .variable .out :: args
  | "read" =>
    let args := [file, formal "value" element .variable .out]
    if op.arity == 2 then return args
    return args ++ [formal "length" (← standardSubtype "natural") .variable .out]
  | "write" => return [file, formal "value" element]
  | _ => return [file]

private partial def resolveImplicit (implicitOp : Units.ImplicitOperator) : AnalyzeM Binding := do
  let .subtype ownerSubtype ← resolveDecl implicitOp.owner true | fail {} .invalidCore "implicit owner is not a type"
  let type := (← subtype ownerSubtype).base
  let owner ← baseOf type
  let kind ← shape type
  let isInteger := integral (← lib) type
  let isNumeric := numeric (← lib) type
  let isPhysical := match kind with | .physical _ => true | _ => false
  let arrayElement := match kind with | .array [_] element => some element | _ => none
  let boolean ← first Builtin.boolean
  let integer ← first Builtin.integer
  let real ← first Builtin.real
  let mut result := owner
  let mut args := List.replicate implicitOp.arity owner
  let mut enabled := true
  match implicitOp.layout with
  | .toString =>
    result ← first Builtin.string
    enabled := scalar (← lib) type || (characterArray? (← lib) type).isSome
  | .toStringDigits =>
    result ← first Builtin.string
    args := [owner, ← standardSubtype "natural"]
  | .toStringFormat =>
    result ← first Builtin.string
    args := [owner, result]
  | .toStringUnit => result ← first Builtin.string
  | .deallocate =>
    let .access _ := kind | fail {} .invalidCore "DEALLOCATE requires an access type"
    let signature : Callable := {
      parameters := [{subtype := ownerSubtype, class_ := .variable, mode := .inout, name := some (.identifier (.basic "p"))}]
      result := none
      pure_ := false }
    bindProfile implicitOp.declaration signature
    return .callable signature
  | .fileProcedure =>
    let .file element := kind | fail {} .invalidCore "file operation requires a file type"
    let openArray := match (← subtype element).constraint with
      | .array ranges => ranges.any Option.isNone
      | _ => false
    enabled := implicitOp.operator != "read" || openArray == (implicitOp.arity == 3)
    if enabled then
      let signature : Callable := {
        parameters := ← fileParameters implicitOp ownerSubtype element, result := none, pure_ := false}
      bindProfile implicitOp.declaration signature
      return .callable signature
  | .endfile =>
    let .file _ := kind | fail {} .invalidCore "ENDFILE requires a file type"
    let signature : Callable := {
      parameters := [{subtype := ownerSubtype, class_ := .file, name := some (.identifier (.basic "f"))}]
      result := some boolean
      pure_ := false }
    bindProfile implicitOp.declaration signature
    return .callable signature
  | .extremum =>
    if let some element := arrayElement then
      let base := (← subtype element).base
      if implicitOp.arity == 1 then
        enabled := scalar (← lib) base
        result ← baseOf base
      else enabled := discrete (← lib) base
    else enabled := implicitOp.arity == 2 && scalar (← lib) type
  | .shift | .reduction =>
    if let some element := arrayElement then
      enabled := [Builtin.bit, Builtin.boolean].contains (← subtype element).base
      if implicitOp.layout == .shift then args := [owner, integer]
      else result ← baseOf (← subtype element).base
    else enabled := false
  | .matching =>
    if let some element := arrayElement then
      enabled := [Builtin.bit, Builtin.logic].contains (← subtype element).base
      result ← baseOf (← subtype element).base
    else enabled := [Builtin.bit, Builtin.logic].contains type
  | .condition => result := boolean
  | .comparison =>
    result := boolean
    if !["=", "/="].contains implicitOp.operator then
      if let .array indices element := kind then
        enabled := indices.length == 1 && discrete (← lib) (← subtype element).base
  | .same =>
    if ["mod", "rem"].contains implicitOp.operator then enabled := isInteger || isPhysical
    else if ["*", "/"].contains implicitOp.operator then enabled := isNumeric
    else if ["and", "or", "nand", "nor", "xor", "xnor", "not"].contains implicitOp.operator then
      let library ← lib
      enabled := [Builtin.boolean, Builtin.bit].contains type ||
        arrayElement.any (fun sid => (library.subtypes[sid.index]?).any (fun s =>
          [Builtin.boolean, Builtin.bit].contains s.base))
    else if implicitOp.operator == "&" then
      enabled := match kind with | .array indices _ => indices.length == 1 | _ => false
  | .exponent => enabled := isNumeric; args := [owner, integer]
  | .integerLeft => enabled := isPhysical; args := [integer, owner]
  | .integerRight => enabled := isPhysical; args := [owner, integer]
  | .realLeft => enabled := isPhysical; args := [real, owner]
  | .realRight => enabled := isPhysical; args := [owner, real]
  | .ratio => enabled := isPhysical; result ← first Builtin.universalInteger
  | .elementLeft | .elementRight | .elementPair =>
    if let some element := arrayElement then
      args := if implicitOp.layout == .elementLeft then [element, owner]
        else if implicitOp.layout == .elementRight then [owner, element] else [element, element]
    else enabled := false
  if !enabled then
    let d ← declaration implicitOp.declaration
    modifyLibrary fun library => {library with names := {library.names with declarations := library.names.declarations.set! implicitOp.declaration.index {d with signature := .disabled}}}
    return .callable {parameters := [], result := none, primitive := some implicitOp.operator}
  let names := match implicitOp.layout with
    | .extremum => ["l", "r"]
    | .toString => ["value"]
    | .toStringDigits => ["value", "digits"]
    | .toStringFormat => ["value", "format"]
    | .toStringUnit => ["value", "unit"]
    | _ => []
  let parameters := args.zipIdx.map fun (sid, i) =>
    let name := names[i]?.map fun n => Names.Designator.identifier (.basic n)
    {subtype := sid, class_ := ObjectClass.constant, name : Formal}
  let signature : Callable := {parameters, result := some result, primitive := some implicitOp.operator}
  bindProfile implicitOp.declaration signature
  return .callable signature

/-- Preserve pathname elements as identifiers. Dots inside an extended
identifier must never be treated as separators. -/
private partial def externalPath (point : Names.Point) (tree : CST.Tree) :
    AnalyzeM (ExternalRoot × List (Names.Designator × Option Expr) × Names.Designator) := do
  let origin ← originAt point tree
  let parts := tree.children.drop 1 |>.takeWhile fun
    | .token t => t.text != ":"
    | _ => true
  let mut path := []
  for (part,i) in parts.zipIdx do
    let .token t := part | continue
    unless [.identifier, .extendedIdentifier].contains t.kind do continue
    let mut index := none
    if let some e := parts[i+2]? then
      if e.kind? == some .expression then
        let v ← resolveExpr point e
        unless discrete (← lib) v.type && v.staticness != .dynamic do
          fail v.origin .typeMismatch "external generate index must be static and discrete"
        index := some v
    path := (Names.Designator.ofToken t,index) :: path
  let (name,none) :: tail := path | fail origin .invalidBinding "missing external object name"
  let tokens := View.directTokens tree
  if tokens[1]?.any (·.text == "@") then
    let (library,none) :: steps := tail.reverse | fail origin .unknownLibrary "missing external library"
    let [id] ← visibleNames point library | fail origin .unknownLibrary "external library is not visible"
    unless (← declaration id).kind == .library do fail origin .unknownLibrary "invalid external library"
    return (.package_ id, steps, name)
  let up := (tokens.filter (·.text == "^")).length
  let anchor := if tokens[1]?.any (·.text == ".") then ExternalRoot.absolute else .relative up
  return (anchor, tail.reverse, name)

/-- Keep a typed external reference until elaboration can identify the
particular object and check its class, bounds and availability. -/
private partial def resolveExternal (point : Names.Point) (tree : CST.Tree) : AnalyzeM Expr := do
  let origin ← originAt point tree
  let sid ← resolveSubtype point (← View.required origin.source .subtypeIndication tree)
  let (anchor, steps, name) ← externalPath point tree
  let (kind, class_) := if View.hasToken "signal" tree then (Names.DeclKind.signal, ObjectClass.signal)
    else if View.hasToken "variable" tree then (.sharedVariable, .variable) else (.constant, .constant)
  let proxy ← internalObject point origin kind {subtype := sid, class_}
  let deferred := (← get).bindingsComplete
  modifyLibrary fun l => {l with externals := l.externals.push {proxy, point, deferred, anchor, steps, name}}
  let type := (← subtype sid).base
  let ref : Expr := {
    type, subtype := some sid, term := .reference proxy, origin,
    staticness := if class_ == .constant then .global else .dynamic}
  if let .array ranges := (← subtype sid).constraint then
    if ranges.all Option.isSome then return {ref with term := .arrayView sid ref}
  return ref

private partial def resolveExpr (point : Names.Point) (tree : CST.Tree) (expected : Option SubtypeId := none) : AnalyzeM Expr := do
  let origin ← originAt point tree
  let expectedType ← expected.mapM fun sid => return (← subtype sid).base
  let expression ← match tree.kind? with
  | some .expression | some .parenthesizedExpr | some .association =>
    let [child] := View.nodes tree | fail origin .unsupported "expected a single expression"
    if View.hasToken "=>" tree then fail origin .unsupported "named associations belong to aggregates or calls"
    resolveExpr point child expected
  | some .externalName => resolveExternal point tree
  | some .literal => resolveLiteral point tree expected
  | some .physicalLiteral =>
    let [number, unit] := tree.tokens | fail origin .invalidLiteral "malformed physical literal"
    let candidates ← denotations (← visibleNames point (Names.Designator.ofToken unit))
    let mut values := []
    for id in candidates do
      if let .unit type scale ← resolveDecl id then
        if expectedType.isNone || expectedType == some type then
          let some (n,d) := numericRatio? number.text | fail origin .invalidLiteral "invalid physical coefficient"
          -- A physical literal denotes an integral number of primary units
          -- before an enclosing unary sign is applied (§5.2.4.1).
          let units := ((Rat.ofInt n / Rat.ofInt d) * scale).floor
          values := values ++ [numberExpr type (Rat.ofInt units) origin]
    let [value] := values | fail origin .ambiguous "physical unit is absent or ambiguous in this context"
    pure value
  | some .name =>
    match View.nodes tree with
    | [child] => resolveExpr point child expected
    | [] => resolveName point tree expected
    | _ => fail origin .unsupported "unsupported name syntax"
  | some .selectedName =>
    -- Package selection is tried first; value selection is type-directed.
    let attempt ← get
    try resolveName point tree expected
    catch errors =>
      set attempt
      let tokens := tree.tokens
      let some fieldToken := tokens.getLast? | fail origin .unresolvedName "missing field name"
      let head := CST.Tree.node .name ((tree.children.dropLast).dropLast)
      -- A declarative region cannot be a record value. Keep the member
      -- diagnostic instead of attempting a value selection on the region.
      let prefixIds ← try resolvedNames point head catch _ => set attempt; pure []
      if let [id] := prefixIds then
        if [.library, .package_, .entity, .architecture, .configuration, .label].contains
            (← declaration id).kind then throw errors
      set attempt
      let record ← resolveExpr point head
      let record ← if let .access designated ← shape record.type then do
        pure ({
          type := (← subtype designated).base, subtype := some designated,
          term := .dereference record, origin} : Expr)
      else do
        if fieldToken.canonical == "all" then
          fail origin .typeMismatch "ALL requires an access value"
        pure record
      if fieldToken.canonical == "all" then pure record
      else do
        let .record fields ← objectShape record | fail origin .typeMismatch "selected value is not a record"
        let some (field, sid) ← fields.findM? fun (field, _) => return (← declaration field).name.key == (Names.Designator.ofToken fieldToken).key
          | fail origin .unresolvedName "unknown record field"
        pure {type := (← subtype sid).base, subtype := some sid, term := .field record field, staticness := record.staticness, origin}

  | some .unaryExpr | some .binaryExpr =>
    let [operator] := View.directTokens tree | fail origin .unsupported "expected one operator"
    resolveCall point tree (.operatorSymbol operator.canonical) (View.nodes tree) expected
  | some .appliedName => resolveApplied point tree expected
  | some .aggregate => resolveAggregate point tree expected
  | some .qualifiedExpr =>
    let mark ← View.required origin.source .name tree
    let sid ← resolveSubtype point (.node .subtypeIndication [mark])
    let qualifiedType := (← subtype sid).base
    if expectedType.any (· != qualifiedType) then fail origin .typeMismatch "qualified expression has a different nominal type"
    let valueTree := (View.nodes tree).getLast!
    let value ← resolveExpr point valueTree (some sid)
    pure {type := value.type, subtype := some sid, term := .qualify sid value, staticness := value.staticness, origin}
  | some .attributeName => resolveAttribute point tree expected
  | some .allocator =>
    let some context := expected | fail origin .ambiguous "allocator requires an expected access type"
    let .access designated ← shape (← subtype context).base | fail origin .typeMismatch "allocator expected type is not access"
    let (allocated, initial) ← match View.child? .qualifiedExpr tree with
      | some qualified => do
        let value ← resolveExpr point qualified
        let some sid := value.subtype | fail origin .invalidCore "qualified allocator lost its subtype"
        pure (sid, some value)
      | none => do
        let sid ← resolveSubtype point (.node .subtypeIndication (View.nodes tree))
        unless fullyConstrained (← lib) sid do
          fail origin .typeMismatch "allocator requires a fully constrained subtype or an initial value"
        pure (sid, none)
    if (← subtype allocated).base != (← subtype designated).base then fail origin .typeMismatch "allocator designated type mismatch"
    pure {type := (← subtype context).base, subtype := expected, term := .allocate allocated initial, origin}
  | _ => fail origin .unsupported s!"unsupported source expression {repr tree.kind?}"
  expectType point tree expected expression

private partial def resolveLiteral (point : Names.Point) (tree : CST.Tree) (expected : Option SubtypeId) : AnalyzeM Expr := do
  let origin ← originAt point tree
  let [token] := tree.tokens | fail origin .invalidLiteral "malformed literal"
  let context ← expected.mapM fun sid => return (← subtype sid).base
  if token.kind == .numeric then
    let some (n,d) := numericRatio? token.text | fail origin .invalidLiteral "invalid numeric literal"
    let realLiteral := token.text.contains '.'
    if !realLiteral && (token.text.toLower.splitOn "e").any (fun e => e.startsWith "-") then fail origin .invalidLiteral "integer literal cannot have a negative exponent"
    let type := context.getD (if realLiteral then Builtin.universalReal else Builtin.universalInteger)
    if !numeric (← lib) type then fail origin .typeMismatch "numeric literal needs a numeric type"
    if realLiteral == integral (← lib) type then fail origin .typeMismatch "integer and real literal categories require an explicit conversion"
    return {numberExpr type (Rat.ofInt n / Rat.ofInt d) origin with subtype := expected}
  if token.canonical == "null" then
    let some type := context | fail origin .ambiguous "null requires an access type context"
    let .access _ ← shape type | fail origin .typeMismatch "null is only an access value"
    return {type, subtype := expected, term := .literal .null_, staticness := .local, origin}
  if token.kind == .character then
    resolveName point tree expected
  else if token.kind == .string || token.kind == .bitString then
    let some type := context | fail origin .ambiguous "string literal requires an array type context"
    let .array indices element ← shape type | fail origin .typeMismatch "string literal expected type is not an array"
    if indices.length != 1 then fail origin .typeMismatch "string literal requires one dimension"
    let .enumeration literals ← shape (← subtype element).base | fail origin .typeMismatch "string element type is not an enumeration"
    let text ← if token.kind == .bitString then
        match BitString.decode token.text with
        | .ok text => pure text
        | .error message => fail origin .invalidLiteral message
      else pure <| String.ofList (token.text.toList.drop 1 |>.dropLast) |>.replace "\"\"" "\""
    let mut values := []
    for ch in text.toList do
      let some (_, position) := literals.zipIdx.find? (fun (literal, _) => literal.key == (Names.Designator.characterLiteral ch).key)
        | fail origin .invalidLiteral "string contains a character outside its element type"
      values := Value.enumeration position :: values
    let sid ← arraySubtypeForLength type expected.get! values.length origin
    return {type, subtype := some sid, term := .literal (.array values.reverse), staticness := .local, origin}
  else fail origin .unsupported "unrecognized literal kind"

/-- Keep the receiver distinct from the method profile. A call to an
unqualified helper inside a protected body inherits its caller's receiver. -/
private partial def methodObject (point : Names.Point) (tree : CST.Tree) (id : DeclId) :
    AnalyzeM (Option DeclId) := do
  let d ← declaration id
  if (← lib).names.scopes[d.scope.index]!.kind != .protected_ then return none
  let head := (tree.tokens.takeWhile (·.text != "(")).map CST.Tree.token
  if head.length < 3 then return none
  let [receiver] ← resolvedNames point (.node .name head.dropLast.dropLast)
    | fail d.origin .invalidBinding "ambiguous protected object"
  return some receiver

private partial def resolveName (point : Names.Point) (tree : CST.Tree) (expected : Option SubtypeId) : AnalyzeM Expr := do
  let origin ← originAt point tree
  let candidates ← resolvedNames point tree
  let context ← expected.mapM fun sid => return (← subtype sid).base
  let mut expressions := []
  for id in candidates do
    -- These names can qualify declarations but cannot supply a value.
    if [.entity, .architecture, .configuration, .label, .component, .library].contains
        (← declaration id).kind then continue
    let binding ← resolveDecl id
    match binding with
    | .arrayAlias view =>
      if context.isNone || context == some view.type then
        expressions := expressions ++ [{view with origin}]
    | .object object =>
      if object.mode == .linkage && !(← get).linkageName then
        fail origin .invalidPortMap "a linkage port can only be associated with a linkage formal"
      let type := (← subtype object.subtype).base
      if context.isNone || context == some type then
        let generated := object.class_ == .loopParameter && ((← site id).tree.kind? == some .forGenerate)
        let staticness := if object.class_ == .generic_ || generated then Staticness.global
          else if object.class_ == .constant then object.initial.map (·.staticness) |>.getD .global else .dynamic
        expressions := expressions ++ [({type, subtype := some object.subtype, term := .reference id, staticness, origin} : Expr)]
    | .enumeration type _ | .unit type _ =>
      if context.isNone || context == some type then
        expressions := expressions ++ [{type, term := .reference id, staticness := .local, origin}]
    | .callable signature =>
      if signature.result.isSome && signature.parameters.all (·.defaultValue.isSome) then
        if context.isNone || context == some (← subtype signature.result.get!).base then
          let args := signature.parameters.filterMap (·.defaultValue)
          expressions := expressions ++ [{
            type := (← subtype signature.result.get!).base,
            term := .call (.declaration id) args, receiver := ← methodObject point tree id,
            staticness := if signature.pure_ then .global else .dynamic, origin}]
    | _ => pure ()
  match expressions with
  | [expr] => return expr
  | [] => fail origin .typeMismatch "name does not denote a value of the expected type"
  | _ => fail origin .ambiguous "value name needs a more specific type context"

/-- Resolve predefined numeric operators before implicit literal conversions.
For exponentiation the base determines the result type. The exponent has
the predefined INTEGER type even when the base is universal (§9.2.8). -/
private partial def universalCall? (point : Names.Point) (op : String)
    (arguments : List CST.Tree) (origin : Origin) : AnalyzeM (Option Expr) := do
  let comparison := ["=", "/=", "<", "<=", ">", ">="].contains op
  unless comparison || ["+", "-", "*", "/", "mod", "rem", "abs", "**"].contains op do return none
  let firstArg :: rest := arguments | return none
  let base ← resolveExpr point firstArg
  unless [Builtin.universalInteger, Builtin.universalReal].contains base.type do return none
  let args ← if op == "**" then do
      let [exponent] := rest | return none
      pure [base, ← resolveExpr point exponent (some (← first Builtin.integer))]
    else do
      let others ← rest.mapM fun arg => resolveExpr point arg
      unless others.all (·.type == base.type) do return none
      if ["mod", "rem"].contains op && base.type == Builtin.universalReal then return none
      pure (base :: others)
  let staticness := args.foldl (fun s e => s.join e.staticness) Staticness.local
  return some {
    type := if comparison then Builtin.boolean else base.type,
    term := .call (.primitive op) args, staticness, origin}

/-- Resolve a call in context, restoring the declaration state before
trying visible overloads if a universal interpretation fails. -/
private partial def resolveCall (point : Names.Point) (tree : CST.Tree) (name : Names.Designator)
    (arguments : List CST.Tree) (expected : Option SubtypeId) : AnalyzeM Expr := do
  let origin ← originAt point tree
  let expectedType ← expected.mapM (fun sid => do return (← subtype sid).base)
  -- The magnitude of INTEGER'LOW can exceed INTEGER'HIGH by one.
  -- Apply unary minus in UNIVERSAL_INTEGER before checking that boundary.
  -- Leave representable magnitudes to ordinary operator lookup.
  if expectedType == some Builtin.integer && name == .operatorSymbol "-" then
    if let [arg] := arguments then
      if let [token] := arg.tokens then
        if token.kind == .numeric && !token.text.contains '.' then
          let literal ← resolveLiteral point arg none
          if let .literal (.number n) := literal.term then
            let integer ← subtype (← first Builtin.integer)
            if !valueFits (← lib) integer (.number n) && valueFits (← lib) integer (.number (-n)) then
              return {numberExpr Builtin.integer (-n) origin with subtype := expected}
  let isComparison := match name with | .operatorSymbol op => ["=", "/=", "<", "<=", ">", ">="].contains op | _ => false
  let mut literalErrors : Diagnostics := []
  if expected.isNone || (isComparison && (expectedType) == some Builtin.boolean) then
    if let .operatorSymbol op := name then
      let saved ← get
      try
        if let some expr ← universalCall? point op arguments origin then return expr
      catch errors => literalErrors := errors.filter (·.code == .invalidLiteral)
      set saved
  let candidates ← denotations (← visibleNames point name)
  -- Try declared operators before reporting a failed universal interpretation.
  -- Preserve the literal's source span if no overload explains the failure.
  try applyCandidates point tree candidates arguments expected origin
  catch errors =>
    if !literalErrors.isEmpty && errors.all (·.code == .typeMismatch) then throw literalErrors
    throw errors

/-- Arrange calls in formal order and check each object class. Individual
associations for one composite must form a single contiguous group. -/
private partial def resolveActuals (point : Names.Point) (signature : Callable)
    (arguments : List CST.Tree) (origin : Origin) : AnalyzeM (List Expr) := do
  let mut ordered : List (Option CST.Tree) := List.replicate signature.parameters.length none
  let mut groups : List (Nat × List Individual) := []
  let mut conversions : List (Nat × List DeclId) := []
  let mut position := 0
  let mut named := false
  for argument in arguments do
    let mut part := none
    let formalIndex ← if View.hasToken "=>" argument then do
      named := true
      let formal :: _ := View.children .expression argument | fail origin .typeMismatch "missing named formal"
      let token :: rest := formal.tokens | fail origin .typeMismatch "missing formal parameter"
      let lookup := fun (t : CST.Token) => signature.parameters.findIdx? fun p =>
        p.name.any (·.key == (Names.Designator.ofToken t).key)
      if let some index := lookup token then
        if !rest.isEmpty then part := some formal
        pure index
      else
        let some applied := (formal.find .appliedName).head?
          | fail origin .unresolvedName "unknown formal parameter"
        let list ← View.required origin.source .associationList applied
        let [inner] := View.children .association list
          | fail origin .typeMismatch "expected one converted formal"
        let [name] := inner.tokens | fail origin .typeMismatch "expected a formal parameter"
        let some index := lookup name | fail origin .unresolvedName "unknown converted formal"
        let head := CST.Tree.node .name ((applied.tokens.takeWhile (·.text != "(")).map CST.Tree.token)
        conversions := (index, ← resolvedNames point head) :: conversions
        pure index
    else do
      if named then fail origin .typeMismatch "positional actual follows named actual"
      let index := position
      position := position+1
      pure index
    if formalIndex ≥ ordered.length || ((ordered[formalIndex]?).bind (fun x => x)).isSome then fail origin .typeMismatch "duplicate or excessive actual parameters"
    if let some formal := part then
      let [_, value] := View.children .expression argument
        | fail origin .typeMismatch "an individual actual cannot be open"
      let some arrow := (View.directTokens argument).find? (·.text == "=>")
        | fail origin .invalidCore "missing association arrow"
      let item : Individual := {path := (selectors formal).drop 1, arrow, value}
      let previous := (groups.lookup formalIndex).getD []
      if !previous.isEmpty && groups.head?.map Prod.fst != some formalIndex then
        fail origin .typeMismatch "individual parameter associations must be contiguous"
      groups := (formalIndex, item :: previous) :: groups
      continue
    if groups.lookup formalIndex |>.isSome then
      fail origin .typeMismatch "whole and individual parameter associations overlap"
    groups := (formalIndex, []) :: groups
    let valueTree := if View.hasToken "open" argument then argument
      else if View.hasToken "=>" argument then (View.children .expression argument).getLast!
      else argument
    ordered := ordered.set formalIndex (some valueTree)
  let mut args := []
  for ((formal, actual), index) in (signature.parameters.zip ordered).zipIdx do
    let items := (groups.lookup index).getD []
    if !items.isEmpty then
      if formal.class_ == .file then fail origin .typeMismatch "file parameters require a whole object"
      let aggregate ← groupedActual items.reverse origin
      let value ← resolveAggregate point aggregate (some formal.subtype)
        ([ObjectClass.variable, .signal].contains formal.class_) true
      if [.signal, .variable].contains formal.class_ then
        for part in actualParts value do
          let some id := denotedObject part | fail part.origin .typeMismatch "expected an object name"
          let .object obj ← resolveDecl id | fail part.origin .typeMismatch "expected an object"
          unless obj.parameterClass.getD obj.class_ == formal.class_ do
            fail part.origin .typeMismatch "wrong class for individual parameter"
          if formal.class_ == .signal && !staticName 1024 part then
            fail part.origin .typeMismatch "a signal actual must be a static signal name"
      args := args ++ [value]
      continue
    let actual := actual.filter fun tree => !tree.tokens.getLast?.any (·.canonical == "open")
    let conversion := conversions.lookup index
    if conversion.isSome && (actual.isNone || formal.class_ != .variable || formal.mode == .in_) then
      fail origin .typeMismatch "a formal conversion requires an output variable"
    let expected := if conversion.isSome && formal.mode == .out then none else some formal.subtype
    let mut expression ← if let some actual := actual then resolveExpr point actual expected
      else match formal.defaultValue with
        | some value => pure value | none => fail origin .typeMismatch "missing required actual parameter"
    -- An omitted input variable receives a value from the declaration.
    -- Only an explicit actual must denote a variable in the caller.
    if actual.isNone && formal.class_ == .variable && formal.mode == .in_ then
      args := args ++ [expression]
      continue
    if formal.class_ == .signal && !isImplicitSignal expression && !staticName 1024 expression then
      fail expression.origin .typeMismatch "a signal actual must be a static signal name"
    if formal.class_ == .signal && formal.mode == .in_ && isImplicitSignal expression then
      args := args ++ [expression]
      continue
    if [.signal, .variable, .file].contains formal.class_ || formal.mode != .in_ then
      let destination := if formal.class_ == .variable && formal.mode != .out then
          parameterDestination expression else expression
      if let some candidates := conversion then
        let some key := formal.declaration | fail origin .invalidCore "missing output formal"
        let input : Expr := {type := (← subtype formal.subtype).base, subtype := some formal.subtype, term := .reference key, origin}
        let viable ← candidates.filterM fun candidate => do
          discard (resolveDecl candidate)
          return (outputConversion? (← lib) candidate input destination.type).isSome
        let [id] := viable | fail origin .typeMismatch "expected one matching formal conversion"
        expression := {expression with copyOut := some id}
      else if formal.mode == .inout && destination.type != (← subtype formal.subtype).base then
        fail origin .typeMismatch "missing outward conversion for inout variable"
      if formal.class_ == .variable && designatesVariable destination then
        args := args ++ [expression]
        continue
      let some actualId := denotedObject destination | fail origin .typeMismatch "signal/output formal needs an object name"
      let .object object ← resolveDecl actualId | fail origin .typeMismatch "formal requires an object"
      let actualClass := object.parameterClass.getD object.class_
      if [.signal, .variable, .file].contains formal.class_ && formal.class_ != actualClass then fail origin .typeMismatch "formal object class does not match its actual"
      if formal.mode != .in_ && (actualClass == .constant || object.class_ == .generic_ || (object.class_ == .signal && object.mode == .in_ && (← declaration actualId).kind == .port)) then
        fail origin .typeMismatch "output formal requires a writable actual"
    args := args ++ [expression]
  return args

/-- An extrema call on universal operands needs no implicit conversions.
Prefer that interpretation when no enclosing type distinguishes the
overloads (§9.3.6). Only a visible, successfully resolved declaration
qualifies. A user-defined overload retains its normal visibility. -/
private partial def universalExtremum (expr : Expr) (state : State) : Bool := Id.run do
  unless [Builtin.universalInteger, Builtin.universalReal].contains expr.type do return false
  let .call (.declaration id) _ := expr.term | return false
  let some (.callable fn) := state.library.bindings[id.index]?.join | return false
  return fn.primitive.any isExtremum

/-- Test the direct call and, when all parameters have defaults, indexing
a parameterless call. Later selections and the expected type must agree
before an interpretation is allowed to contribute to ambiguity. -/
private partial def applyCandidates (point : Names.Point) (tree : CST.Tree) (candidates : List DeclId)
    (arguments : List CST.Tree) (expected : Option SubtypeId) (origin : Origin)
    (suffixes : List (List CST.Tree) := []) : AnalyzeM Expr := do
  let baseline ← get
  let expectedType ← expected.mapM fun sid => return (← subtype sid).base
  let mut successes : List (Expr × State) := []
  let mut errors : Diagnostics := []
  -- Two predefined concatenation profiles share each left parameter.
  -- Rechecking a long left-associated expression for both profiles at
  -- every level costs exponential time. Reuse its resolution only within
  -- this call, including the exact subtype table produced by that branch.
  let mut leftOperands : List (SubtypeId × Except Diagnostics (Expr × State)) := []
  for id in candidates do
    set baseline
    let .callable signature ← resolveDecl id | continue
    let some result := signature.result | continue
    let type := (← subtype result).base
    let canIndex := !arguments.isEmpty && signature.parameters.all (·.defaultValue.isSome) &&
      !(arguments.any (View.hasToken "=>")) && (← shape type) matches .array ..
    let alternatives := (arguments, suffixes) ::
      (if canIndex then [([], arguments :: suffixes)] else [])
    let resolved ← get
    for (actuals, selections) in alternatives do
      set resolved
      try
        let context := if selections.isEmpty then expectedType else none
        -- A ratio of physical values returns UNIVERSAL_INTEGER. Wrap the call
        -- in the contextual conversion while preserving its declared signature.
        let adapt ← if type == Builtin.universalInteger && signature.primitive == some "/" &&
            context.any (integral (← lib)) then do
          let firstArg :: _ := signature.parameters | pure false
          let kind ← shape (← subtype firstArg.subtype).base
          pure (kind matches .physical _)
        else pure false
        if !adapt && context.any (· != type) then
          fail origin .typeMismatch "call result has a different nominal type"
        let args ← if signature.primitive == some "&" &&
            (baseline.bindingsComplete || baseline.resolved.contains id) &&
            actuals.length == 2 && !(actuals.any (View.hasToken "=>")) then do
          let [l, r] := signature.parameters | fail origin .invalidCore "invalid concatenation profile"
          let [a, b] := actuals | fail origin .invalidCore "missing concatenation operand"
          let left ← match leftOperands.lookup l.subtype with
            | some cached => pure cached
            | none => do
              let attempt ← try
                  let expr ← resolveExpr point a (some l.subtype)
                  pure (Except.ok (expr, ← get))
                catch e => pure (Except.error e)
              leftOperands := (l.subtype, attempt) :: leftOperands
              pure attempt
          match left with
          | .error e => throw e
          | .ok (expr, state) =>
            set state
            pure [expr, ← resolveExpr point b (some r.subtype)]
        else resolveActuals point signature actuals origin
        let joined := args.foldl (fun s e => s.join e.staticness) Staticness.local
        let staticness := if !signature.pure_ then Staticness.dynamic else if signature.primitive.isSome then joined else Staticness.global.join joined
        let expression : Expr := {
          type, subtype := some result, term := .call (.declaration id) args,
          receiver := ← methodObject point tree id, staticness, origin}
        let expression := match context with
          | some target => if adapt && target != type then
              {type := target, term := .convert target expression, staticness, origin} else expression
          | none => expression
        let mut selected := expression
        for indices in selections do
          selected ← resolveArray point selected indices origin
        successes := successes ++ [(← expectType point tree expected selected, ← get)]
      catch failure => errors := errors ++ failure
  set baseline
  if expected.isNone && successes.length > 1 then
    if let [(expr, state)] := successes.filter (fun (expr, state) => universalExtremum expr state) then
      set state
      return expr
  match successes with
  | [(expr, state)] => set state; return expr
  | [] =>
    if let some significant := errors.find? (fun e => e.code == .unresolvedName || e.code == .unsupported || e.code == .cyclicDependency || e.code == .invalidLiteral) then throw [significant]
    fail origin .typeMismatch "no compatible subprogram overload"
  | _ => fail origin .ambiguous "multiple subprogram overloads match this context"

private partial def resolveApplied (point : Names.Point) (tree : CST.Tree) (expected : Option SubtypeId) : AnalyzeM Expr := do
  let origin ← originAt point tree
  let head := CST.Tree.node .name (tree.children.filter (fun child => child.kind? != some .associationList))
  let saved ← get
  let candidates ← try pure (some (← resolvedNames point head)) catch _ => set saved; pure none
  let actuals := View.children .association (← View.required origin.source .associationList tree)
  if candidates.isNone then
    -- For f(3)(1), resolving f(3) alone can discard the information that
    -- its result must itself be an array. Keep all trailing index lists.
    let mut root := head
    let mut lists := [actuals]
    for _ in [:tree.tokens.length] do
      let some inner := View.child? .appliedName root | break
      let args ← View.required origin.source .associationList inner
      lists := View.children .association args :: lists
      root := .node .name (inner.children.filter (·.kind? != some .associationList))
    if let firstArgs :: later@(_ :: _) := lists then
      let ids ← try resolvedNames point root catch _ => set saved; pure []
      let library ← lib
      if !ids.isEmpty && ids.all (fun id => library.names.declarations[id.index]!.kind == .function_) then
        return ← applyCandidates point tree ids firstArgs expected origin later
    let value ← resolveExpr point head
    return ← resolveArray point value actuals origin
  let candidates := candidates.getD []
  for id in candidates do let _ ← resolveDecl id; pure ()
  if let [id] := candidates then
    match ← resolveDecl id with
    | .subtype sid =>
      let [actual] := actuals | fail origin .typeMismatch "conversion requires one argument"
      let value ← resolveExpr point actual
      let target := (← subtype sid).base
      let valid ← if target == value.type then pure true
        else if numeric (← lib) target && numeric (← lib) value.type then pure true
        else match ← shape target, ← shape value.type with
          | .array indices element, .array otherIndices otherElement =>
            pure (indices.length == otherIndices.length && (← subtype element).base == (← subtype otherElement).base)
          | _, _ => pure false
      if !valid then fail origin .typeMismatch "types are not closely related for conversion"
      return {type := target, subtype := some sid, term := .convert target value, staticness := value.staticness, origin}
    | .arrayAlias view => resolveArray point view actuals origin
    | .object object =>
      if object.mode == .linkage && !(← get).linkageName then
        fail origin .invalidPortMap "a linkage port can only be associated with a linkage formal"
      let array : Expr := {
        type := (← subtype object.subtype).base, subtype := some object.subtype,
        term := .reference id, staticness := if object.class_ == .generic_ then .global else if object.class_ == .constant then object.initial.map (·.staticness) |>.getD .global else .dynamic, origin}
      resolveArray point array actuals origin

    | _ => applyCandidates point tree candidates actuals expected origin
  else applyCandidates point tree candidates actuals expected origin

private partial def resolveArray (point : Names.Point) (array : Expr) (actuals : List CST.Tree) (origin : Origin) : AnalyzeM Expr := do
  let array ← if let .access sid ← shape array.type then do
    pure ({type := (← subtype sid).base, subtype := some sid, term := .dereference array, origin} : Expr)
  else pure array
  let .array indices element ← objectShape array | fail origin .typeMismatch "indexed object is not an array"
  let mut slice? := none
  if let [actual] := actuals then
    if let [arg] := View.nodes actual then
      if arg.kind? == some .range || (rangeAttribute? arg).isSome then slice? := some arg
      else if let some name := View.child? .name arg then
        let saved ← get
        try
          if let [id] ← resolvedNames point name then
            if [.type_, .subtype_].contains (← declaration id).kind then slice? := some arg
        catch _ => pure ()
        set saved
  if let some bounds := slice? then
    if indices.length != 1 then fail origin .typeMismatch "slice requires a one-dimensional array"
    let range ← resolveRange point bounds (some (← subtype indices[0]!).base)
    let source ← subtype (array.subtype.getD (← first array.type))
    let sid ← addSubtype {source with constraint := .array [some range], declaration := none}
    return {type := array.type, subtype := some sid, term := .slice array range, staticness := array.staticness, origin}
  if actuals.length != indices.length then fail origin .typeMismatch "wrong number of array indices"
  let mut expressions := []
  for (actual, index) in actuals.zip indices do
    if (View.child? .range actual).isSome then
      fail (← originAt point actual) .typeMismatch "a slice requires a one-dimensional array"
    expressions := expressions ++ [← resolveExpr point actual (some index)]
  return {
    type := (← subtype element).base, subtype := some element, term := .index array expressions,
    staticness := expressions.foldl (fun s e => s.join e.staticness) array.staticness, origin}

/-- A named array association can use a discrete range attribute as
its choice. Resolve that range before treating the syntax as a scalar
expression so unconstrained formals keep their actual direction. -/
private partial def arrayChoice (point : Names.Point) (index : SubtypeId) (choice : CST.Tree) :
    AnalyzeM Choice := do
  if choice.kind? == some .choice && View.hasToken "others" choice then return .others
  if choice.kind? == some .range || (rangeAttribute? choice).isSome then
    return .range (← resolveRange point choice (some (← subtype index).base))
  return .value (← resolveExpr point choice (some index))

/-- A sequence contributes its actual length. An open formal or a
function result can defer that length until the aggregate is evaluated. -/
private partial def sequenceLength (library : Library) (value : Expr) : Option Nat := do
  let subtype ← attributeSubtype library (.value value)
  let .array [some range] := subtype.constraint | none
  rangeLength library range

/-- A positional or discrete-range association can denote one element or
a sequence (§9.3.3.3). Resolve from the same state so speculative subtypes
cannot leak into the other interpretation. Bounds do not break a tie. -/
private partial def arrayMember (point : Names.Point) (tree : CST.Tree) (element : SubtypeId)
    (array : TypeId) (choices : List Choice) : AnalyzeM Expr := do
  let single := resolveExpr point tree (some element)
  unless choices.isEmpty || choices matches [.range _] do return ← single
  let initial ← get
  let sequence := resolveExpr point tree (some (← baseOf array))
  let probe := {initial with pendingBounds := some (initial.pendingBounds.getD [])}
  match single.run probe, sequence.run probe with
  | .ok (e, _), .ok _ =>
    fail e.origin .ambiguous "array association can denote either an element or a sequence"
  | .ok (e, state), .error _ | .error _, .ok (e, state) =>
    if initial.pendingBounds.isSome then set state
    else
      if let some (first :: rest) := state.pendingBounds then throw (first :: rest)
      set {state with pendingBounds := none}
    return e
  | .error errors, .error _ => throw errors

/-- Resolve record fields or one array dimension of an aggregate. A
target has the source type but its associations must name destinations.
Nested matrix rows are checked before the outer constraint is applied. -/
private partial def resolveAggregate (point : Names.Point) (tree : CST.Tree) (expected : Option SubtypeId)
    (target := false) (individual := false) : AnalyzeM Expr := do
  let origin ← originAt point tree
  let some sid := expected | fail origin .ambiguous "aggregate requires a composite type context"
  let context ← subtype sid
  let associations := View.children .association tree
  let mut items := []
  let mut named := false
  if target && associations.any (fun a => (View.children .choice a).any (View.hasToken "others" ·)) then
    fail origin .typeMismatch "others is not allowed in an aggregate target"
  let mut actual := sid
  let mut used : List DeclId := []
  let mut position := 0
  match context.shape (← shape context.base) with
  | .record fields =>
    for association in associations do
      let expressions := View.children .expression association
      let isNamed := View.hasToken "=>" association
      if !isNamed && named then fail origin .typeMismatch "positional association follows named association"
      named := named || isNamed
      let selected ← if isNamed then do
        if (View.children .choice association).any (fun c => View.hasToken "others" c) then
          if (View.nodes association).length != 2 || association != associations.getLast! then
            fail origin .typeMismatch "others must occur alone in the final record association"
          pure (fields.filter (fun (id,_) => !used.contains id))
        else
          let choiceTrees := expressions.dropLast
          let mut selected := []
          for choice in choiceTrees do
            let [token] := choice.tokens | fail origin .typeMismatch "record aggregate choice must be a simple name"
            let key := (Names.Designator.ofToken token).key
            let some field ← fields.findM? fun (id,_) => return (← declaration id).name.key == key
              | fail origin .unresolvedName "unknown aggregate field"
            selected := selected ++ [field]
          pure selected
      else
        let some field := fields[position]? | fail origin .typeMismatch "too many record aggregate elements"
        position := position+1
        pure [field]
      let (_, firstType) :: rest := selected | fail origin .typeMismatch "empty or redundant aggregate choice"
      -- One expression can cover several fields of the same type. Each
      -- field still imposes its own subtype constraint (§9.3.3.2).
      let common := (← subtype firstType).base
      for (_, fieldType) in rest do
        unless (← subtype fieldType).base == common do
          fail origin .typeMismatch "record choices must select fields of the same type"
      let some valueTree := expressions.getLast? | fail origin .unsupported "missing aggregate value"
      for (field, fieldType) in selected do
        if used.contains field then fail origin .typeMismatch "record field is associated twice"
        used := used ++ [field]
        let value ← if (target || individual) && (View.child? .aggregate valueTree).isSome then
          resolveAggregate point (← View.required origin.source .aggregate valueTree)
            (some fieldType) target individual
        else resolveExpr point valueTree (if target then none else some fieldType)
        unless value.type == (← subtype fieldType).base do
          fail value.origin .typeMismatch "record field has the wrong type"
        items := items ++ [AggregateItem.mk [.field field] value]
    if used.length != fields.length then fail origin .typeMismatch "record aggregate does not cover every field"
    -- Canonical field order, retaining field identity in each association.
    items := fields.filterMap fun (field,_) => items.find? (fun item => item.choices == [.field field])
  | .array indices element =>
    let index :: rest := indices | fail origin .invalidCore "array has no dimensions"
    let constraints := match context.constraint with
      | .array rs => rs
      | _ => List.replicate indices.length none
    let bounds := constraints.head?.join
    let child ← if rest.isEmpty then pure element else rowContext rest element constraints.tail
    let mut trailing := none
    let mut outer := bounds
    let mut width := some 0
    let mut others := false
    for association in associations do
      let expressions := View.children .expression association
      let isNamed := View.hasToken "=>" association
      if others then fail origin .typeMismatch "others must be the last array association"
      if !isNamed && named then fail origin .typeMismatch "positional association follows named association"
      named := named || isNamed
      let some valueTree := expressions.getLast? | fail origin .unsupported "missing aggregate value"
      let choices ← if isNamed then
          (View.nodes association).dropLast.mapM (arrayChoice point index)
        else pure []
      let value ← if (target || individual) && (View.child? .aggregate valueTree).isSome then
          resolveAggregate point (← View.required origin.source .aggregate valueTree)
            (some child) target individual
        else if target then resolveExpr point valueTree
        else if !rest.isEmpty then do
          -- Subaggregates supply their own bounds. An assignment check
          -- against a row template would hide the bounds we must compare.
          if let some row := View.child? .aggregate valueTree then
            resolveAggregate point row (some child)
          else resolveExpr point valueTree (some child)
        else arrayMember point valueTree child context.base choices
      if value.type == context.base then
        let length := sequenceLength (← lib) value
        if target && length.isNone then
          fail value.origin .typeMismatch "aggregate target requires a constrained vector"
        width := width.bind fun total => length.map (total + ·)
      else
        if target && value.type != (← subtype child).base then
          fail value.origin .typeMismatch "aggregate target element has the wrong type"
        width := width.map (· + 1)
      if !rest.isEmpty then
        unless value.term matches .aggregate _ | .literal (.array _) do
          fail value.origin .typeMismatch "expected a subaggregate"
        let .array ranges := (← subtype (value.subtype.getD child)).constraint
          | fail value.origin .invalidCore "subaggregate has no constraints"
        if let some previous := trailing then
          unless sameRanges (← lib) previous ranges do
            fail value.origin .typeMismatch "subaggregates have different bounds"
        trailing := some ranges
      if choices.contains .others then others := true
      if (target || value.type == context.base) && isNamed then
        match choices with
        | [.range range] =>
          if value.type != context.base then
            fail value.origin .typeMismatch "a range target requires an array name"
          if bounds.any (·.direction != range.direction) then
            fail value.origin .typeMismatch "array association direction differs from the aggregate"
          if let some expected := rangeLength (← lib) range then
            if (sequenceLength (← lib) value).any (· != expected) then
              fail value.origin .typeMismatch "array association length differs from its choice"
        | [.value _] =>
          if value.type == context.base then fail value.origin .typeMismatch "expected one array element"
        | _ => fail value.origin .typeMismatch "expected one choice per array association"
      items := items ++ [AggregateItem.mk choices value]
    if named then
      -- §9.3.3.3 permits a positional prefix only before a single
      -- final others association, never before explicit index choices.
      let positional := (items.takeWhile (·.choices.isEmpty)).length
      if others && items.getLast?.any (·.choices != [.others]) then
        fail origin .typeMismatch "others must be the only choice in its association"
      if positional > 0 && (!others || positional + 1 != items.length) then
        fail origin .typeMismatch "array aggregate mixes positional and named choices"
      if let some range := bounds then
        if let some length := rangeLength (← lib) range then
          if positional > length then
            fail origin .typeMismatch "too many positional elements in array aggregate"
      let mut covered : Std.TreeSet Int := {}
      let mut inferred := none
      let indexType := (← subtype index).base
      let isInteger := integral (← lib) indexType
      let indexValue (n : Int) : Value := if isInteger then .number (Rat.ofInt n) else .enumeration n.toNat
      for item in items do
        for choice in item.choices do
          let points ← match choice with
            | .others => pure []
            | .value value =>
              if individual && value.staticness != .local then
                fail value.origin .typeMismatch "individual formal must be locally static"
              let some n := staticValue (← lib) value >>= rank? | do
                unless !target && items.length == 1 && item.choices.length == 1 do
                  fail origin .typeMismatch "a nonstatic aggregate choice must occur alone"
                inferred := some ({left := value, right := value, direction := .to} : DiscreteRange)
                continue
              pure [n]
            | .range range =>
              if individual && (range.left.staticness != .local || range.right.staticness != .local) then
                fail range.left.origin .typeMismatch "individual formal must be locally static"
              let some length := rangeLength (← lib) range | do
                unless !target && items.length == 1 && item.choices.length == 1 do
                  fail origin .typeMismatch "a nonstatic aggregate choice must occur alone"
                inferred := some range
                continue
              let some a := staticValue (← lib) range.left >>= rank?
                | fail origin .invalidCore "aggregate range lost its left bound"
              if length == 0 && (items.length != 1 || item.choices.length != 1) then
                fail origin .typeMismatch "a null range must be the sole choice of an array aggregate"
              if length > 100000 then fail origin .unsupported "aggregate overlap analysis exceeds its explicit resource bound"
              pure ((List.range length).map fun (n : Nat) => if range.direction == .to then a+(n : Int) else a-(n : Int))
            | _ => fail origin .invalidCore "record field in array aggregate"
          for point in points do
            if covered.contains point then fail origin .typeMismatch "overlapping array aggregate choices"
            covered := covered.insert point
            if !valueFits (← lib) (← subtype index) (indexValue point) then fail origin .typeMismatch "aggregate choice outside index subtype"
            if let some bounds := bounds.filter (fun _ => others || individual) then
              if !valueFits (← lib) {base := indexType, constraint := .scalar bounds} (indexValue point) then fail origin .typeMismatch "aggregate choice outside expected bounds"
      if let some range := inferred then
        let indexDirection := match (← subtype index).constraint with
          | .scalar r => r.direction | _ => .to
        let inferredDirection := if items.any (·.value.type == context.base) then
            range.direction else indexDirection
        let direction := bounds.map (·.direction) |>.getD inferredDirection
        outer := some (if range.direction == direction then range else
          {range with direction, left := range.right, right := range.left})
      else if !others then
        let chunk := items.find? (fun i => i.value.type == context.base)
        let direction := chunk.bind fun i => match i.choices with
          | [.range range] => some range
          | _ => none
        outer := some (← namedRange index (bounds.orElse fun _ => direction) covered.toList items origin)
      else if bounds.isNone then fail origin .typeMismatch "others aggregate requires constrained bounds"
      if target then
        let library ← lib
        let key := fun (item : AggregateItem) => match item.choices with
          | [.value v] => (staticValue library v >>= rank?).getD 0
          | [.range r] => min ((staticValue library r.left >>= rank?).getD 0)
              ((staticValue library r.right >>= rank?).getD 0)
          | _ => 0
        let ascending := outer.any (·.direction == .to)
        items := items.mergeSort fun x y => if ascending then key x ≤ key y else key y ≤ key x
    else if bounds.isNone then outer ← width.mapM fun n => positionalRange index n origin
    if let some range := bounds then
      if let some length := rangeLength (← lib) range then
        let library ← lib
        let count := if named then outer.bind (rangeLength library) else width
        if count.any (· != length) then
          fail origin .typeMismatch "array aggregate length differs from its constraint"
    let constraints := outer :: trailing.getD []
    let library ← lib
    let unchanged := match context.constraint with
      | .array expected => sameRanges library expected constraints
      | _ => false
    if !unchanged then
      actual ← addSubtype {context with constraint := .array constraints, declaration := none}
  | _ => fail origin .typeMismatch "aggregate expected type is not composite"
  return {
    type := context.base, subtype := some actual, term := .aggregate items,
    staticness := items.foldl (fun s i => s.join i.value.staticness) Staticness.local, origin}

/-- Driver attributes select a static name whose interface permits a driver. -/
private partial def checkDriverAttribute (signal : Expr) (origin : Origin) :
    AnalyzeM Unit := do
  unless staticName 1024 signal do
    fail origin .typeMismatch "driver attributes require a static signal name"
  let some id := denotedObject signal | fail origin .typeMismatch "expected a driven signal"
  let d ← declaration id
  let .object obj ← resolveDecl id | fail origin .typeMismatch "expected a signal"
  if (d.kind == .port || d.kind == .parameter) && obj.mode == .in_ then
    fail origin .typeMismatch "driver attributes require an output or bidirectional interface"
  if obj.signalKind == .implicitGuard then
    fail origin .typeMismatch "implicit GUARD has no driver"

/-- Check the signal prefix and any static time argument. DELAYED retains the prefix subtype. -/
private partial def resolveSignalAttribute (point : Names.Point) (signal : Expr) (origin : Origin)
    (name : String) (trees : List CST.Tree) (result : TypeId → TypeId) :
    AnalyzeM Expr := do
  if name == "driving" || name == "driving_value" then
    checkDriverAttribute signal origin
  unless isImplicitSignal signal do
    unless staticName 1024 signal do fail origin .typeMismatch "signal attribute requires a static signal name"
    let some id := denotedObject signal | fail origin .typeMismatch "attribute requires a signal"
    let .object obj ← resolveDecl id | fail origin .typeMismatch "attribute requires a signal"
    if obj.parameterClass == some .signal && implicitSignalName name then
      fail origin .typeMismatch s!"attribute '{name}' is not allowed on a signal parameter"
    unless obj.parameterClass.getD obj.class_ == .signal do
      fail origin .typeMismatch "attribute requires a signal"
  if trees.length > (if timedSignalAttribute name then 1 else 0) then
    fail origin .typeMismatch "wrong number of signal attribute arguments"
  let args ← trees.mapM fun tree => do
    let arg ← resolveExpr point tree (some (← first Builtin.time))
    if arg.staticness == .dynamic then
      fail arg.origin .typeMismatch "signal attribute time must be static"
    if let some (.number n) := staticValue (← lib) arg then
      if n < 0 then fail arg.origin .invalidLiteral "signal attribute time must be nonnegative"
    return arg
  let type := result signal.type
  let sid ← if name == "delayed" then pure signal.subtype else pure (some (← first type))
  return {
    type, subtype := sid, term := .attribute_ (.value signal) name args,
    staticness := .dynamic, origin}

/-- Resolve the dimension and staticness of an array or scalar bound attribute. -/
private partial def boundAttribute (point : Names.Point) (origin : Origin) (base : AttributePrefix)
    (context : Subtype) (name : String) (trees : List CST.Tree) :
    AnalyzeM Expr := do
  let mut args := []
  let mut staticness := Staticness.local
  let type ← do
    match ← shape context.base with
    | .array dimensions _ =>
      if trees.length > 1 then fail origin .typeMismatch "array attribute takes at most one dimension"
      args ← trees.mapM (fun tree => do resolveExpr point tree (some (← first Builtin.integer)))
      let dimension ← if let some arg := args.head? then
        let some n := staticValue (← lib) arg >>= rank? | fail origin .unsupported "array attribute dimension must be static"
        if n < 1 || n > dimensions.length then fail origin .typeMismatch "array attribute dimension out of range"
        pure (n.toNat-1)
      else pure 0
      if let .array ranges := context.constraint then
        if let some range := ranges[dimension]?.join then
          staticness := range.left.staticness.join range.right.staticness
        else
          staticness := .dynamic
          if let .value {term := .reference id, ..} := base then
            if [.port, .generic_].contains (← declaration id).kind then staticness := .global
      else staticness := .dynamic
      let indexType := (← subtype dimensions[dimension]!).base
      pure (if name == "length" then Builtin.integer else if name == "ascending" then Builtin.boolean else indexType)
    | _ =>
      if !scalar (← lib) context.base || name == "length" || !trees.isEmpty then fail origin .typeMismatch "invalid scalar bound attribute"
      staticness := match context.constraint with | .scalar r => r.left.staticness.join r.right.staticness | _ => .local
      pure (if name == "ascending" then Builtin.boolean else context.base)
  return {type, term := .attribute_ base name args, staticness, origin}

/-- Attribute selection uses the identities of both declarations. The
value expression was bound at the specification, before any inner hiding. -/
private partial def userAttribute (point : Names.Point) (tree : CST.Tree)
    (designator : CST.Token) (origin : Origin) : AnalyzeM Expr := do
  let [attr] ← visibleNames point (Names.Designator.ofToken designator)
    | fail origin .unresolvedName s!"attribute '{designator.text}' is not uniquely visible"
  unless (← declaration attr).kind == .attribute_ do
    fail origin .typeMismatch "attribute designator does not denote an attribute"
  let parts := tree.children.takeWhile fun
    | .token t => t.text != "'"
    | _ => true
  let head := CST.Tree.node .name (parts.filter (·.kind? != some .signature))
  let mut candidates ← resolvedNames point head
  if let some signature := View.child? .signature tree then
    let profile ← aliasProfile point signature
    let env := (← lib).names
    candidates := candidates.filter fun id => env.declarations[id.index]!.signature == .resolved profile
  let [target] := candidates | fail origin .ambiguous "attribute prefix does not designate a unique entity"
  let some spec := (← lib).attributes.find? (fun a => a.target == target && a.attributeId == attr)
    | fail origin .unresolvedName "no attribute specification for this declaration"
  if spec.value.origin.source == origin.source &&
      (spec.value.origin.span.bind fun v => origin.span.map (fun u => decide (u.start < v.start))).getD false then
    fail origin .unresolvedName "attribute used before its specification"
  if let some args := View.child? .associationList tree then
    return ← resolveArray point spec.value (View.children .association args) origin
  return {spec.value with origin}

/-- Name attributes describe the spelling of an alias, not its target.
Only the simple name is independent of the elaborated hierarchy. -/
private partial def nameAttribute (point : Names.Point) (tree : CST.Tree)
    (name : String) (origin : Origin) : AnalyzeM Expr := do
  let parts := tree.children.takeWhile fun
    | .token t => t.text != "'"
    | _ => true
  let head := CST.Tree.node .name (parts.filter (·.kind? != some .signature))
  let mut ids ← match head.tokens with
    | [t] => visibleNames point (Names.Designator.ofToken t)
    | _ => resolvedNames point head
  if let some signature := View.child? .signature tree then
    let profile ← aliasProfile point signature
    let env := (← lib).names
    ids := ids.filter fun id => env.declarations[id.index]!.signature == .resolved profile
  let [id] := ids | fail origin .ambiguous "name attribute requires one declaration"
  if name == "simple_name" then
    let text := (← declaration id).name.simpleName
    let sid ← arraySubtypeForLength Builtin.string (← first Builtin.string) text.length origin
    let value := Value.array (text.toList.map fun c => .enumeration c.toNat)
    return {type := Builtin.string, subtype := some sid, term := .literal value, staticness := .local, origin}
  return {
    type := Builtin.string, subtype := some (← first Builtin.string)
    term := .nameOf id (name == "instance_name"), staticness := .global, origin}

/-- Dispatch attributes after separating the prefix from the optional arguments. -/
private partial def resolveAttribute (point : Names.Point) (tree : CST.Tree) (_expected : Option SubtypeId) : AnalyzeM Expr := do
  let origin ← originAt point tree
  let tokens := View.directTokens tree
  let some token := (tokens.dropWhile (·.text != "'") |>.drop 1).head?
    | fail origin .unsupported "missing attribute name"
  let name := token.canonical
  let trees := (View.child? .associationList tree).map (View.children .association) |>.getD []
  if ["simple_name", "path_name", "instance_name"].contains name then
    let value ← nameAttribute point tree name origin
    if trees.isEmpty then return value
    return ← resolveArray point value trees origin
  if let some result := signalAttributeResult? name then
    let parts := tree.children.takeWhile fun
      | .token t => t.text != "'"
      | _ => true
    let signal ← resolveExpr point (.node .name parts)
    return ← resolveSignalAttribute point signal origin name trees result
  unless ["left", "right", "high", "low", "length", "ascending", "pos", "val", "succ",
      "pred", "leftof", "rightof", "image", "value"].contains name do
    return ← userAttribute point tree token origin
  let (base, sid) ← attributePrefix point tree
  let context ← subtype sid
  if ["left", "right", "high", "low", "length", "ascending"].contains name then
    return ← boundAttribute point origin base context name trees
  let .subtype _ := base | fail origin .typeMismatch "function attribute requires a subtype prefix"
  let physical := (← shape context.base) matches .physical _
  if !scalar (← lib) context.base || (!["image", "value"].contains name && !physical && !discrete (← lib) context.base) then
    fail origin .typeMismatch "function attribute has an invalid prefix type"
  let [tree] := trees | fail origin .typeMismatch "function attribute requires one argument"
  let arg ← if name == "val" then do
      let position ← resolveExpr point tree
      unless ← integralType position.type do fail origin .typeMismatch "VAL requires an integer position"
      pure position
    else resolveExpr point tree (some (← first (if name == "value" then Builtin.string else context.base)))
  let type := if name == "pos" then Builtin.integer else if name == "image" then Builtin.string else context.base
  return {type, term := .attribute_ base name [arg], staticness := arg.staticness, origin}

private partial def resolveProcedure (point : Names.Point) (tree : CST.Tree) : AnalyzeM (DeclId × List Expr × Option DeclId) := do
  let origin ← originAt point tree
  let name := (View.child? .name tree).getD tree
  let applied := (name.find .appliedName).head?
  let head := applied.map (fun node => CST.Tree.node .name (node.children.filter (fun child => child.kind? != some .associationList))) |>.getD name
  let arguments := applied.bind (View.child? .associationList) |>.map (View.children .association) |>.getD []
  let candidates ← resolvedNames point head
  let baseline ← get
  let mut successes : List ((DeclId × List Expr) × State) := []
  let mut failures : Diagnostics := []
  for id in candidates do
    set baseline
    try
      let .callable signature ← resolveDecl id | fail origin .typeMismatch "called name is not a procedure"
      if signature.result.isSome then fail origin .typeMismatch "function call cannot be a procedure statement"
      let args ← resolveActuals point signature arguments origin
      successes := successes ++ [((id,args), ← get)]
    catch errors => failures := failures ++ errors
  set baseline
  match successes with
  | [((id, args), state)] =>
    set state
    return (id, args, ← methodObject point head id)
  | [] =>
    if let some error := failures.head? then throw [error]
    fail origin .typeMismatch "no procedure overload matches"
  | _ => fail origin .ambiguous "multiple procedure overloads match"

end

/-- The entity class in an attribute specification refers to the VHDL
object class of a formal, including implicit port and generic classes. -/
private def attributeClass (library : Library) (id : DeclId) : Option String := do
  let d ← library.names.declarations[id.index]?
  match d.kind with
  | .entity => return "entity"
  | .architecture => return "architecture"
  | .configuration => return "configuration"
  | .package_ => return "package"
  | .function_ => return "function"
  | .procedure => return "procedure"
  | .type_ => return "type"
  | .subtype_ => return "subtype"
  | .component => return "component"
  | .group_ => return "group"
  | .label => return "label"
  | .physicalUnit => return "units"
  | .enumerationLiteral => return "literal"
  | .constant | .generic_ => return "constant"
  | .signal | .port => return "signal"
  | .variable | .sharedVariable => return "variable"
  | .file => return "file"
  | .parameter =>
    let .object obj ← library.bindings[id.index]?.join | none
    match obj.parameterClass with
    | some .signal => return "signal"
    | some .variable => return "variable"
    | some .file => return "file"
    | _ => return "constant"
  | _ => none

/-- Select only declarations from this immediate declarative part.
Design units are identified by their own scope, since the declaration
itself belongs to the enclosing library or secondary-unit namespace. -/
private def attributeTargets (spec : Units.AttributeSite) (kind : String) :
    AnalyzeM (List DeclId) := do
  let point := spec.visibleAt
  let origin := View.origin spec.source spec.tree
  let region := (← lib).names.scopes[point.scope.index]!
  for id in region.declarations do
    if (← declaration id).kind == .parameter then discard (resolveDecl id)
  let library ← lib
  let candidates := if ["entity", "architecture", "configuration", "package"].contains kind then
      (library.index.units.toList.filter (·.scope == point.scope)).map (·.declaration)
    else region.declarations
  let candidates := candidates.filter fun id =>
    let d := library.names.declarations[id.index]!
    -- Statement labels are implicitly declared in the enclosing declarative
    -- part even though their text occurs after BEGIN.
    (d.kind == .label || d.ordinal < point.before) && d.completionOf.isNone && d.signature != .disabled &&
      attributeClass library id == some kind
  if View.hasToken "all" spec.tree || View.hasToken "others" spec.tree then return candidates
  let mut targets := []
  let nodes := View.nodes spec.tree
  for (tag, i) in nodes.zipIdx do
    if tag.kind? != some .name then continue
    let [token] := tag.tokens | fail origin .typeMismatch "an attribute entity tag must be a simple designator"
    let name := Names.Designator.ofToken token
    -- An alias and its original designate the same entity for duplicate
    -- checks. Resolve the spelling first, then enforce the original's scope.
    let aliases := region.declarations.filter fun id =>
      let d := library.names.declarations[id.index]!
      d.ordinal < point.before && d.name.key == name.key && [.alias_, .overloadAlias].contains d.kind
    let originals ← denotations aliases
    let mut selected := candidates.filter fun id =>
      library.names.declarations[id.index]!.name.key == name.key || originals.contains id
    if let some signature := nodes[i+1]? then
      if signature.kind? == some .signature then
        let profile ← aliasProfile point signature
        selected := selected.filter fun id => library.names.declarations[id.index]!.signature == .resolved profile
    if selected.isEmpty then
      fail (View.origin spec.source tag) .unresolvedName
        s!"no earlier {kind} named '{name.spelling}' in this declarative part"
    targets := targets ++ selected
  return targets

/-- Resolve attribute type marks at their declaration points. -/
private def attributeMarks : AnalyzeM (List (DeclId × SubtypeId)) := do
  let library ← lib
  let mut marks := []
  for source in library.index.declarations do
    let d ← declaration source.declaration
    if d.kind != .attribute_ then continue
    let mark ← View.required d.origin.source .name source.tree
    let sid ← resolveSubtype source.visibleAt (.node .subtypeIndication [mark])
    if containsAccess (← lib) sid then
      fail d.origin .typeMismatch "an attribute cannot have an access type or an access subelement"
    if (← shape (← subtype sid).base) matches .file _ | .protected_ .. then
      fail d.origin .typeMismatch "an attribute cannot have file type or protected type"
    marks := (source.declaration, sid) :: marks
  return marks

/-- Capture a nonstatic specification once per elaboration. The ordinal
places its initializer after earlier objects and before later consumers. -/
private def captureAttribute (spec : Units.AttributeSite) (sid : SubtypeId) (value : Expr) :
    AnalyzeM Expr := do
  if value.staticness != .dynamic then return value
  let capture ← internalObject spec.visibleAt value.origin .constant {
    subtype := value.subtype.getD sid, class_ := .constant, initial := some value}
  modifyLibrary fun l => {l with captures := (capture, spec.visibleAt.before) :: l.captures}
  return {value with term := .reference capture, staticness := .global}

/-- Resolve group members at the source point. Labels are implicitly
declared in the enclosing declarative part even if written after BEGIN. -/
private def groupMember (point : Names.Point) (tree : CST.Tree) (kind : String) : AnalyzeM DeclId := do
  let origin ← originAt point tree
  unless (tree.find .attributeName).isEmpty do
    fail origin .typeMismatch "a group constituent cannot be an attribute name"
  let env := (← lib).names
  let candidates ← if kind == "label" && tree.tokens.length == 1 then
      pure (env.scopes[point.scope.index]!.declarations.filter fun id =>
        env.declarations[id.index]!.name.key == (Names.Designator.ofToken tree.tokens[0]!).key)
    else if !(tree.find .appliedName).isEmpty then do
      let value ← resolveExpr point tree
      let some id := denotedObject value | fail origin .typeMismatch "a group cannot select a function result"
      pure [id]
    else resolvedNames point tree
  let library ← lib
  let [target] := candidates.filter (fun id => attributeClass library id == some kind)
    | fail origin .typeMismatch s!"group constituent must denote a unique {kind}"
  return target

/-- Validate arity and entity classes before storing a group's members.
A boxed final entry contributes zero or more constituents (§6.9). -/
private def checkGroup (id : DeclId) : AnalyzeM Unit := do
  let source ← site id
  let origin := (← declaration id).origin
  let head :: members := View.children .name source.tree | fail origin .invalidCore "missing group template"
  let [template] ← resolvedNames source.visibleAt head | fail origin .ambiguous "ambiguous group template"
  unless (← declaration template).kind == .groupTemplate do
    fail origin .typeMismatch "expected a group template"
  let tree := (← site template).tree
  let classes := ((View.directTokens tree).drop 4).filterMap fun token =>
    if [",", "<>", ")", ";"].contains token.text then none else some token.canonical
  let repeated := View.hasToken "<>" tree
  unless members.length == classes.length || (repeated && members.length + 1 ≥ classes.length) do
    fail origin .typeMismatch "group size does not match its template"
  let mut result := []
  for member in members, i in [:members.length] do
    let some kind := classes[i]?.orElse (fun _ => classes.getLast?)
      | fail origin .invalidCore "group template has no entity classes"
    result := (← groupMember source.visibleAt member kind) :: result
  modifyLibrary fun library => {library with groups := library.groups.push (id, result.reverse)}

/-- Check each user attribute against its declared type. Coverage belongs
to one attribute, class and region. OTHERS excludes earlier explicit
associations, whereas ALL must not repeat any of them (LRM §7.2). -/
private def checkAttributes : AnalyzeM Unit := do
  let library ← lib
  let marks ← attributeMarks
  let mut covered := []
  let mut closed := []
  for spec in library.index.attributeSites do
    let origin := View.origin spec.source spec.tree
    let tokens := View.directTokens spec.tree
    let some token := tokens[1]? | fail origin .invalidCore "missing attribute designator"
    let name := Names.Designator.ofToken token
    let [attr] ← visibleNames spec.visibleAt name
      | fail origin .unresolvedName s!"attribute '{name.spelling}' is not uniquely visible"
    let some (_, sid) := marks.find? (·.1 == attr)
      | fail origin .typeMismatch s!"'{name.spelling}' does not denote an attribute"
    let _ :: cls :: _ := tokens.dropWhile (·.text != ":")
      | fail origin .invalidCore "missing attribute entity class"
    let kind := cls.canonical
    let key := (spec.visibleAt.scope, attr, kind)
    if closed.contains key then fail origin .duplicate "attribute specification follows others or all"
    let others := View.hasToken "others" spec.tree
    if others || View.hasToken "all" spec.tree then closed := key :: closed
    let targets ← attributeTargets spec kind
    let value ← resolveExpr spec.visibleAt (← View.required spec.source .expression spec.tree) (some sid)
    let foreign := name.key == "id:foreign" && some (← declaration attr).scope ==
      (← declaration (← library.index.standardDeclarations).2).memberScope
    if foreign || ["entity", "architecture", "configuration", "package"].contains kind then
      if value.staticness != .local then fail origin .typeMismatch "attribute value must be locally static"
    let value ← captureAttribute spec sid value
    for target in targets do
      if covered.contains (attr, target) then
        if others then continue
        fail origin .duplicate "attribute already specified for this declaration"
      covered := (attr, target) :: covered
      modifyLibrary fun library => {library with
        attributes := library.attributes.push ⟨attr, target, value⟩}
      if foreign && ["function", "procedure"].contains kind then
        modifyLibrary fun library => {library with foreignBodies := target :: library.foreignBodies}

private def bootstrap (index : Units.Index) : Result Library := do
  let mut library ← bootstrapStandard index
  if let some link := index.packageLinks.find? (!·.specialized) then
    let d ← index.names.getDeclaration link.declaration
    errorAt d.origin .unsupported "generic package specialization is pending"
  let names := index.names
  for site in index.declarations do
    let d := names.declarations[site.declaration.index]!
    if d.kind != .type_ || (library.bindings[site.declaration.index]!).isSome then continue
    let type : TypeId := ⟨library.types.size⟩
    let sid : SubtypeId := ⟨library.subtypes.size⟩
    let baseSid : SubtypeId := ⟨library.subtypes.size+1⟩
    library := {library with
      types := library.types.push {shape := .incomplete, firstSubtype := sid, baseSubtype := baseSid, declaration := some site.declaration, name := d.name.spelling},
      subtypes := (library.subtypes.push {base := type, declaration := some site.declaration}).push {base := type},
      bindings := library.bindings.set! site.declaration.index (some (.subtype sid))}
  return library

/-- Enforce declarative-part restrictions while the lexical owner is
available. Interface objects have distinct declaration kinds, so signal
parameters and component ports are unaffected by the local-object rules. -/
private def checkRegion (kind : Names.ScopeKind) (d : Names.Declaration) : Result Unit := do
  if d.kind == .sharedVariable && [.process_, .subprogram, .protected_].contains kind then
    errorAt d.origin .typeMismatch "shared variable in a local declarative region"
  if d.kind == .variable && ![.process_, .subprogram, .protected_].contains kind then
    errorAt d.origin .typeMismatch "a non-shared variable requires a process, subprogram or protected body"
  if [.signal, .component].contains d.kind && [.process_, .subprogram].contains kind then
    errorAt d.origin .typeMismatch "a process or subprogram cannot declare signals or components"

/-- Compare the two sets of bindings for an interface package with an explicit
map or the default map. Equal spellings alone cannot establish identity. -/
private def checkGenericMaps : AnalyzeM Unit := do
  let library ← lib
  for check in library.index.genericChecks do
    let ⟨_, required, supplied⟩ := check
    let d ← declaration required
    let other ← declaration supplied
    if d.kind == .package_ && d.memberScope == other.memberScope then continue
    let matchesMap ← match ← resolveDecl required, ← resolveDecl supplied with
      | .subtype a, .subtype b => do
        let left ← subtype a
        let right ← subtype b
        if left.base == right.base && left.constraint != right.constraint then
          modifyLibrary fun lib => {lib with pendingMaps := lib.pendingMaps.push check}
        pure (left.base == right.base)
      | .alias_ a, .alias_ b => pure (a == b)
      | .object a, .object b => do
        match a.initial.bind (staticValue library), b.initial.bind (staticValue library) with
        | some x, some y => pure (x == y)
        | _, _ =>
          modifyLibrary fun lib => {lib with pendingMaps := lib.pendingMaps.push check}
          pure true
      | _, _ => pure false
    unless matchesMap do
      fail other.origin .typeMismatch "actual does not match the interface package generic map"

/-- Resolve source declarations, subtype constraints, object initializers and
subprogram profiles without instantiation. Statement bodies remain pending. -/
def analyzeIndex (index : Units.Index) : Result Library := do
  index.validate
  let library ← bootstrap index
  let preResolved := library.names.declarations.toList.zipIdx.filterMap fun (_, id) =>
    if (library.bindings[id]!).isSome && !index.declarations.any (·.declaration.index == id) then some (Id.mk id) else none
  let action : AnalyzeM Unit := do
    checkAttributes
    for id in [:index.names.declarations.size] do
      let d := index.names.declarations[id]!
      liftM <| checkRegion index.names.scopes[d.scope.index]!.kind d
      if d.kind == .group_ then checkGroup ⟨id⟩
      if [.type_, .subtype_, .enumerationLiteral, .physicalUnit, .function_, .procedure, .subprogramTemplate,
          .constant, .signal, .variable, .sharedVariable, .file, .generic_, .port, .parameter, .field, .loopParameter,
          .alias_, .overloadAlias].contains d.kind then
        let _ ← resolveDecl ⟨id⟩
        pure ()
    for (owner, _) in index.protectedBodies do
      let some members := index.names.declarations[owner.index]!.memberScope | continue
      for id in index.names.scopes[members.index]!.declarations do
        let d ← declaration id
        if [.function_, .procedure].contains d.kind &&
            !(← lib).names.declarations.any (·.completionOf == some id) then
          fail d.origin .invalidBinding "protected method has no conforming body"
    checkGenericMaps
  let (_, state) ← action.run {library, resolved := preResolved}
  validateLibrary state.library
  return state.library

/-- General type/declaration analysis; does not claim statement or hierarchy elaboration. -/
def analyzeFiles (files : List SourceFile) : Result Library := do
  analyzeIndex (← indexFiles files)

/-!
## Resolving expressions during a statement pass

The sequential and concurrent passes validate the library at their boundaries.
Inside a pass, validate each new expression against its updated subtype table.
Revalidating every declaration and earlier constraint at every syntax node
makes large testbenches quadratic. Standalone queries below still check both
the input and the resulting library.
-/

namespace Batch

/-- Resolve an expression against a checked library and validate the
result, including any newly inferred array constraints. -/
private def checkedExpression (library : Library) (action : AnalyzeM Expr) : Result (Expr × Library) := do
  let (expression, state) ← action.run {library, bindingsComplete := true}
  validateExpression state.library 1024 expression
  return (expression, state.library)

/-- Analyze another expression in a source lexical scope. New constrained subtypes
are returned in the updated library alongside the expression. -/
def analyzeExpression (library : Library) (point : Names.Point) (tree : CST.Tree)
    (expected : Option SubtypeId := none) : Result (Expr × Library) :=
  checkedExpression library (resolveExpr point tree expected)

/-- Bind only the root of the designator to the interface. Analyze selectors
at the association site, where the caller's constants and subtypes are visible. -/
def analyzeFormalName (library : Library) (point : Names.Point) (tree : CST.Tree)
    (formals : List DeclId) : Result (Expr × Library) :=
  checkedExpression library do
    let origin ← originAt point tree
    let some token := tree.tokens.head? | fail origin .invalidPortMap "missing formal designator"
    let key := (Names.Designator.ofToken token).key
    let some id := formals.find? (fun id => library.names.declarations[id.index]!.name.key == key)
      | fail origin .invalidPortMap "formal does not belong to the selected interface"
    modify fun s => {s with linkageName := true, formalRoot := some (token, id)}
    let selection ← resolveExpr point tree
    unless denotedObject selection == some id && locallyStaticName 1024 selection do
      fail origin .invalidPortMap "individual formal must be a locally static name"
    return selection

/-- Resolve a conversion designator with the same alias, visibility and
template rules as a call. An indexed formal can have identical syntax. -/
def conversionCandidates (library : Library) (point : Names.Point) (tree : CST.Tree) :
    Result (List DeclId) := do
  let (ids, _) ← (resolvedNames point tree).run {library, bindingsComplete := true}
  return ids

/-- Resolve the inverse conversion in a LINKAGE association. The port
analyzer checks that the argument is a static signal name. -/
def analyzeLinkageActual (library : Library) (point : Names.Point) (tree : CST.Tree)
    (expected : Option SubtypeId) : Result (Expr × Library) :=
  checkedExpression library do
    modify fun s => {s with linkageName := true}
    resolveExpr point tree expected

/-- A linkage actual permits association-only access to a static signal name. -/
def analyzePortName (library : Library) (point : Names.Point) (tree : CST.Tree)
    (expected : Option SubtypeId) : Result (Expr × Library) :=
  checkedExpression library do
    modify fun s => {s with linkageName := true}
    let value ← resolveExpr point tree expected
    let some root := denotedObject value | fail value.origin .invalidPortMap "expected a signal name"
    let .object obj ← resolveDecl root | fail value.origin .invalidPortMap "expected a signal"
    unless obj.class_ == .signal && staticName 1024 value do
      fail value.origin .invalidPortMap "linkage association requires a static signal name"
    return value

/-- Resolve an aggregate target only after its source establishes a
composite type. Array associations may name whole slices (§§10.5–10.6). -/
def analyzeTargetAggregate (library : Library) (point : Names.Point) (tree : CST.Tree)
    (expected : SubtypeId) : Result (Expr × Library) :=
  checkedExpression library (resolveAggregate point tree (some expected) true)

/-- VHDL-2008 §9.2.9 first resolves a condition as BOOLEAN. Only if no
such interpretation exists may the visible condition operators be tried.
Roll back inferred constraints before trying that second interpretation.
Ordinary BOOLEAN assignments never enter this path. -/
def analyzeCondition (point : Names.Point) (tree : CST.Tree) : StateT Library (Except Diagnostics) Expr :=
  fun library => checkedExpression library do
    let expected := some (← first Builtin.boolean)
    let baseline ← get
    try
      resolveExpr point tree expected
    catch errors =>
      if errors.any (·.code != .typeMismatch) then throw errors
      set baseline
      try
        resolveCall point tree (.operatorSymbol "??") [tree] expected
      catch conversion =>
        if conversion.any (·.code == .ambiguous) then throw conversion
        throw errors

/-- Resolve a procedure in the current statement pass. -/
def analyzeProcedureCall (library : Library) (point : Names.Point) (tree : CST.Tree)
    : Result ((DeclId × List Expr × Option DeclId) × Library) := do
  let (call, state) ← (resolveProcedure point tree).run {library, bindingsComplete := true}
  return (call, state.library)

/-- Resolve and check the discrete type of a range within a statement pass. -/
def analyzeDiscreteRange (library : Library) (point : Names.Point) (tree : CST.Tree)
    (expected : Option TypeId := none) : Result (DiscreteRange × Library) := do
  let (range, state) ← (resolveRange point tree expected).run {library, bindingsComplete := true}
  if !discrete state.library range.left.type then errorAt range.left.origin .typeMismatch "range is not discrete"
  return (range, state.library)

end Batch

/-- Validate both boundaries of a standalone semantic query. -/
private def query (library : Library) (action : Library → Result (α × Library)) :
    Result (α × Library) := do
  validateLibrary library
  let (value, updated) ← action library
  validateLibrary updated
  return (value, updated)

/-- Check an expression at a lexical point, including inferred subtype constraints. -/
def analyzeExpression (library : Library) (point : Names.Point) (tree : CST.Tree)
    (expected : Option SubtypeId := none) : Result (Expr × Library) :=
  query library fun lib => Batch.analyzeExpression lib point tree expected

/-- Resolve a writable aggregate using the source's composite subtype. -/
def analyzeTargetAggregate (library : Library) (point : Names.Point) (tree : CST.Tree)
    (expected : SubtypeId) : Result (Expr × Library) :=
  query library fun lib => Batch.analyzeTargetAggregate lib point tree expected

/-- Resolve a standalone condition and validate its updated library. -/
def analyzeCondition (point : Names.Point) (tree : CST.Tree) : StateT Library (Except Diagnostics) Expr :=
  fun lib => query lib (Batch.analyzeCondition point tree).run

/-- Resolve the procedure, ordered actual arguments and optional protected receiver. -/
def analyzeProcedureCall (library : Library) (point : Names.Point) (tree : CST.Tree)
    : Result ((DeclId × List Expr × Option DeclId) × Library) :=
  query library fun lib => Batch.analyzeProcedureCall lib point tree

/-- Analyze a discrete range outside a statement pass. -/
def analyzeDiscreteRange (library : Library) (point : Names.Point) (tree : CST.Tree)
    (expected : Option TypeId := none) : Result (DiscreteRange × Library) :=
  query library fun lib => Batch.analyzeDiscreteRange lib point tree expected

/-- Resolve a subtype indication at a lexical point, preserving symbolic bounds. -/
def analyzeSubtype (library : Library) (point : Names.Point) (tree : CST.Tree) : Result (SubtypeId × Library) := do
  validateLibrary library
  let (sid, state) ← (resolveSubtype point tree).run {library, bindingsComplete := true}
  validateLibrary state.library
  return (sid, state.library)

end LeanVHDL.ResolvedCore.Semantic

namespace LeanVHDL.ResolvedCore.Semantic

/-- Analyze and retain evidence of the independent stage invariant check. -/
def analyzeCheckedFiles (files : List SourceFile) : Result CheckedLibrary := do
  checkLibrary (← analyzeFiles files)

end LeanVHDL.ResolvedCore.Semantic
