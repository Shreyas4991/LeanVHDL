/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Eval

/-!
# Validation of typed libraries

The semantic validator checks that declarations, type and subtype tables, and typed
expressions agree. It verifies references, callable signatures, composite shapes and
statically known constraints.

`checkLibrary` packages a library with evidence that it passed these checks. Sequential and
concurrent statements have their own validators.
-/

namespace LeanVHDL.ResolvedCore.Semantic

private def require (condition : Bool) (message : String) (origin : Origin := {}) : Result Unit :=
  if condition then .ok () else errorAt origin .invalidCore message
private def getType (library : Library) (id : TypeId) : Result NominalType :=
  match library.types[id.index]? with | some t => .ok t | none => errorAt {} .invalidCore "invalid semantic type reference"
private def getSubtype (library : Library) (id : SubtypeId) : Result Subtype :=
  match library.subtypes[id.index]? with | some t => .ok t | none => errorAt {} .invalidCore "invalid semantic subtype reference"
private def getBinding (library : Library) (id : DeclId) : Result Binding :=
  match library.bindings[id.index]?.join with | some b => .ok b | none => errorAt {} .invalidCore "invalid semantic declaration binding"

/-- Recover the variable beneath an optional inward conversion. The
conversion result supplies the formal value but is never a writable name. -/
def parameterDestination (actual : Expr) : Expr :=
  let inner := match actual.term with
    | .checkSubtype _ value => value
    | _ => actual
  match inner.term with
  | .call _ [arg] | .convert _ arg => arg
  | _ => actual

/-- Construct the outward expression for a single candidate. A conversion
function must match both base types. A type mark must denote the actual's
base type and the operand must be closely related (§6.5.7). -/
def outputConversion? (library : Library) (id : DeclId) (input : Expr)
    (target : TypeId) : Option Expr := do
  let binding ← library.bindings[id.index]?.join
  match binding with
  | .callable signature =>
    let [param] := signature.parameters | none
    let sid ← signature.result
    guard ((← library.subtypes[param.subtype.index]?).base == input.type &&
      (← library.subtypes[sid.index]?).base == target && param.class_ == .constant)
    return {type := target, subtype := some sid, origin := input.origin, term := .call (.declaration id) [input]}
  | .subtype sid =>
    guard ((← library.subtypes[sid.index]?).base == target)
    if input.type != target && !(numeric library target && numeric library input.type) then
      let .array dims elem := (← library.types[target.index]?).shape | none
      let .array otherDims otherElem := (← library.types[input.type.index]?).shape | none
      guard (dims.length == otherDims.length &&
        (← library.subtypes[elem.index]?).base == (← library.subtypes[otherElem.index]?).base)
    return {type := target, subtype := some sid, origin := input.origin, term := .convert target input}
  | _ => none

def valueHasType (library : Library) : Nat → TypeId → Value → Bool
  | 0, _, _ => false
  | fuel+1, type, value =>
    match (library.types[type.index]?).map NominalType.shape, value with
    | some (.enumeration literals), .enumeration n => n < literals.length
    | some .integer, .number n | some .universalInteger, .number n => n.den == 1
    | some .real, .number _ | some .universalReal, .number _ | some (.physical _), .number _ => true
    | some (.array _ element), .array values =>
      (library.subtypes[element.index]?).any (fun s => values.all (valueHasType library fuel s.base))
    | some (.record fields), .record values => fields.length == values.length &&
      (fields.zip values).all (fun ((_,sid),value) => (library.subtypes[sid.index]?).any (fun s => valueHasType library fuel s.base value))
    | some (.access _), .pointer _ | some (.access _), .null_ => true
    | _, _ => false

private def noValueCycle (library : Library) : Nat → List TypeId → TypeId → Bool
  | 0, _, _ => false
  | fuel+1, path, id =>
    if path.contains id then false else
    match (library.types[id.index]?).map NominalType.shape with
    | some (.array _ element) => (library.subtypes[element.index]?).any (fun s => noValueCycle library fuel (id::path) s.base)
    | some (.record fields) => fields.all (fun (_,sid) => (library.subtypes[sid.index]?).any (fun s => noValueCycle library fuel (id::path) s.base))
    | some _ => true
    | none => false

private def validateResolution (library : Library) : Nat → TypeId → Resolution → Result Unit
  | 0, _, _ => errorAt {} .invalidCore "resolution exceeds validation depth"
  | fuel+1, target, resolution => do
    match resolution with
    | .function_ id =>
      let .callable signature ← getBinding library id | errorAt {} .invalidCore "resolver is not a function"
      let [formal] := signature.parameters | errorAt {} .invalidCore "resolver must have one parameter"
      let some result := signature.result | errorAt {} .invalidCore "resolver has no result"
      require (signature.pure_ && formal.class_ == .constant && formal.mode == .in_ && (← getSubtype library result).base == target) "invalid resolver result or parameter class"
      let .array [_] element := (← getType library (← getSubtype library formal.subtype).base).shape | errorAt {} .invalidCore "resolver input is not a one-dimensional array"
      require ((← getSubtype library element).base == target) "resolver input element mismatch"
    | .element child =>
      let .array _ element := (← getType library target).shape | errorAt {} .invalidCore "element resolution on non-array"
      validateResolution library fuel (← getSubtype library element).base child
    | .record fields =>
      let .record members := (← getType library target).shape | errorAt {} .invalidCore "field resolution on non-record"
      require ((fields.map Prod.fst).eraseDups.length == fields.length) "duplicate resolved fields"
      for (field, child) in fields do
        let some (_,sid) := members.find? (fun (id,_) => id == field) | errorAt {} .invalidCore "resolved field not in record"
        validateResolution library fuel (← getSubtype library sid).base child

/-- Retrieve dimensions without guessing an unconstrained formal's bounds. -/
private def arrayRanges (library : Library) (expr : Expr) : List (Option DiscreteRange) :=
  match (attributeSubtype library (.value expr)).map Subtype.constraint with
  | some (.array ranges) => ranges
  | _ => []

/-- A statically known index can be checked against the actual array
constraint, which may be narrower than the declared index subtype. -/
private def checkIndex (library : Library) (bounds : DiscreteRange) (index : Expr) : Result Unit := do
  if let some value := staticValue library index then
    unless valueFits library {base := index.type, constraint := .scalar bounds} value do
      errorAt index.origin .typeMismatch "static array index outside its bounds"

/-- Strict analysis promotes a provable array length mismatch. An unknown
length stays a runtime check, as do dimensions of unconstrained formals. -/
private def checkLengths (library : Library) (target : Subtype) (value : Expr) : Result Unit := do
  let .array ranges := target.constraint | return
  for dest in ranges, src in arrayRanges library value do
    if let (some a, some b) := (dest, src) then
      if let (some m, some n) := (rangeLength library a, rangeLength library b) then
        if m != n then errorAt value.origin .typeMismatch s!"array length {n} does not match target length {m}"

/-- A selected call must designate a public operation of this particular
receiver type. Private helpers use the enclosing frame instead. -/
def validateReceiver (library : Library) (receiver : Option DeclId) (method : DeclId)
    (origin : Origin) : Result Unit := do
  let some id := receiver | return
  let .object obj ← getBinding library id | errorAt origin .invalidCore "receiver is not an object"
  let type ← getType library (← getSubtype library obj.subtype).base
  let .protected_ members _ := type.shape | errorAt origin .invalidCore "receiver has no protected type"
  let d ← library.names.getDeclaration method
  require (members == d.scope) "method is not public on this receiver" origin

/-- Reference and typing validation of resolved expressions, independent of source parsing. -/
def validateExpression (library : Library) : Nat → Expr → Result Unit
  | 0, expr => errorAt expr.origin .invalidCore "expression exceeds validation depth"
  | fuel+1, expr => do
    let type ← getType library expr.type
    if let some sid := expr.subtype then require ((← getSubtype library sid).base == expr.type) "expression subtype/base mismatch" expr.origin
    match expr.term with
    | .literal value => require (valueHasType library 1024 expr.type value) "literal/type mismatch" expr.origin
    | .nameOf id _ =>
      discard (library.names.getDeclaration id)
      require (expr.type == Builtin.string) "name attributes require STRING" expr.origin
    | .reference id =>
      match ← getBinding library id with
      | .object object => require ((← getSubtype library object.subtype).base == expr.type) "object reference/type mismatch" expr.origin
      | .enumeration t _ | .unit t _ => require (t == expr.type) "literal declaration/type mismatch" expr.origin
      | _ => errorAt expr.origin .invalidCore "reference is not a value declaration"
    | .call callee args =>
      for arg in args do validateExpression library fuel arg
      match callee with
      | .declaration id =>
        validateReceiver library expr.receiver id expr.origin
        let .callable signature ← getBinding library id | errorAt expr.origin .invalidCore "callee is not a subprogram"
        let some result := signature.result | errorAt expr.origin .invalidCore "procedure used as expression"
        require (signature.parameters.length == args.length && (← getSubtype library result).base == expr.type) "call result/arity mismatch" expr.origin
        for (formal,actual) in signature.parameters.zip args do
          require ((← getSubtype library formal.subtype).base == actual.type) "call actual/formal nominal type mismatch" actual.origin
          if formal.class_ == .signal && formal.mode == .in_ && isImplicitSignal actual then
            continue
          for part in actualParts actual do
            if formal.class_ == .signal && !staticName 1024 part then
              errorAt actual.origin .typeMismatch "a signal actual must be a static signal name"
            if [.signal, .variable, .file].contains formal.class_ then
              let some id := denotedObject part | errorAt actual.origin .invalidCore "signal actual is not a name"
              let .object object ← getBinding library id | errorAt actual.origin .invalidCore "signal actual is not an object"
              require (object.parameterClass.getD object.class_ == formal.class_) "signal actual is not a signal" actual.origin
      | .primitive op =>
        let universal := [Builtin.universalInteger, Builtin.universalReal]
        let comparison := ["=", "/=", "<", "<=", ">", ">="].contains op
        let validArgs := match op, args with
          | "**", [base, exponent] => universal.contains base.type && exponent.type == Builtin.integer
          | _, _ => args.all (fun a => universal.contains a.type)
        require ((comparison || ["+", "-", "*", "/", "mod", "rem", "abs", "**"].contains op) &&
          (universal.contains expr.type || (expr.type == Builtin.boolean && comparison)) &&
          !args.isEmpty && args.length ≤ 2 && validArgs) "invalid universal primitive call" expr.origin
      if library.strictBounds && integral library expr.type then
        let op := match callee with
          | .primitive op => some op
          | .declaration id => match library.bindings[id.index]?.join with
            | some (.callable sig) => sig.primitive
            | _ => none
        if op == some "**" then
          if let some exponent := args[1]? then
            if let some n := staticValue library exponent >>= rank? then
              if n < 0 then errorAt exponent.origin .typeMismatch "integer exponent must be nonnegative"
      if let .primitive op := callee then
        require (primitiveSignature library op (args.map (·.type)) expr.type) "universal primitive signature mismatch" expr.origin
    | .dereference base =>
      validateExpression library fuel base
      let .access sid := (← getType library base.type).shape | errorAt expr.origin .invalidCore "dereference of non-access value"
      require ((← getSubtype library sid).base == expr.type) "dereference type mismatch" expr.origin
    | .field base id =>
      validateExpression library fuel base
      let .record fields := (← getType library base.type).shape | errorAt expr.origin .invalidCore "field selected from non-record"
      let some (_, sid) := fields.find? (fun (field,_) => field == id) | errorAt expr.origin .invalidCore "field does not belong to record"
      require ((← getSubtype library sid).base == expr.type) "field result/type mismatch" expr.origin
    | .index base indices =>
      validateExpression library fuel base
      let .array dimensions element := (← getType library base.type).shape | errorAt expr.origin .invalidCore "index of non-array"
      require (dimensions.length == indices.length && (← getSubtype library element).base == expr.type) "index result/arity mismatch" expr.origin
      for (sid,index) in dimensions.zip indices do
        validateExpression library fuel index
        require ((← getSubtype library sid).base == index.type) "array index/type mismatch" index.origin
      if library.strictBounds then
        for bounds in arrayRanges library base, index in indices do
          if let some range := bounds then checkIndex library range index
    | .slice base range =>
      validateExpression library fuel base
      let .array indices _ := (← getType library base.type).shape | errorAt expr.origin .invalidCore "slice of non-array"
      require (indices.length == 1 && expr.type == base.type) "invalid slice result" expr.origin
      validateExpression library fuel range.left
      validateExpression library fuel range.right
      require (range.left.type == range.right.type && range.left.type == (← getSubtype library indices[0]!).base) "slice bound/type mismatch" expr.origin
      if let [some bounds] := arrayRanges library base then
        if bounds.directionOf.isNone && range.directionOf.isNone && bounds.direction != range.direction then
          errorAt expr.origin .typeMismatch "slice direction differs from the array direction"
        -- The bounds of a null slice need not belong to the prefix range.
        if library.strictBounds && (rangeLength library range).any (· > 0) then
          checkIndex library bounds range.left
          checkIndex library bounds range.right
    | .aggregate items =>
      match type.shape with
      | .record fields =>
        require (fields.length == items.length) "record aggregate coverage mismatch" expr.origin
        for ((field,sid), item) in fields.zip items do
          require (item.choices == [.field field] && item.value.type == (← getSubtype library sid).base) "record aggregate field/type mismatch" expr.origin
          validateExpression library fuel item.value
      | .array indices element =>
        require (!indices.isEmpty) "array has no index subtype" expr.origin
        for item in items do
          if indices.length == 1 then
            require (item.value.type == (← getSubtype library element).base ||
                item.value.type == expr.type)
              "array aggregate element/type mismatch" item.value.origin
          else
            let row ← getType library item.value.type
            require (row.shape == .array indices.tail element && (item.value.term matches .aggregate _ | .literal (.array _)))
              "invalid subaggregate dimensions" item.value.origin
          validateExpression library fuel item.value
          for choice in item.choices do
            match choice with
            | .others => pure ()
            | .field _ => errorAt expr.origin .invalidCore "record field in array aggregate"
            | .value value =>
              validateExpression library fuel value
              require (value.type == (← getSubtype library indices[0]!).base) "aggregate choice/type mismatch" value.origin
            | .range range =>
              validateExpression library fuel range.left
              validateExpression library fuel range.right
              require (range.left.type == range.right.type && range.left.type == (← getSubtype library indices[0]!).base) "aggregate range/type mismatch" expr.origin
      | _ => errorAt expr.origin .invalidCore "aggregate has a scalar type"
    | .arrayView sid value | .qualify sid value | .checkSubtype sid value =>
      validateExpression library fuel value
      let target ← getSubtype library sid
      require (target.base == expr.type && value.type == expr.type) "qualification/type mismatch" expr.origin
      if library.strictBounds then checkLengths library target value
    | .convert target value =>
      validateExpression library fuel value
      require (target == expr.type) "conversion target mismatch" expr.origin
      let related ← if value.type == target || (numeric library target && numeric library value.type) then pure true else
        match type.shape, (← getType library value.type).shape with
        | .array dims elem, .array otherDims otherElem => pure (dims.length == otherDims.length && (← getSubtype library elem).base == (← getSubtype library otherElem).base)
        | _, _ => pure false
      require related "invalid conversion between unrelated types" expr.origin
    | .attribute_ base name args =>
      let sid ← match base with
        | .value value =>
          validateExpression library fuel value
          let some sid := value.subtype | errorAt expr.origin .invalidCore "attribute prefix lacks a subtype"
          pure sid
        | .subtype sid => pure sid
      let context ← getSubtype library sid
      let shape := (← getType library context.base).shape
      for arg in args do validateExpression library fuel arg
      if let some expected := signalAttributeType? context.base name then
        let .value value := base | errorAt expr.origin .invalidCore "signal attribute has a type prefix"
        unless isImplicitSignal value do
          let some id := denotedObject value
            | errorAt expr.origin .invalidCore "signal attribute prefix is not an object"
          let .object object ← getBinding library id
            | errorAt expr.origin .invalidCore "signal attribute prefix is not an object"
          require (object.parameterClass.getD object.class_ == .signal)
            "signal attribute prefix is not a signal" expr.origin
          require (!(object.parameterClass == some .signal && implicitSignalName name))
            "implicit signal attribute on a formal signal parameter" expr.origin
        require (expr.type == expected) "signal attribute result mismatch" expr.origin
        require (args.length ≤ (if timedSignalAttribute name then 1 else 0))
          "signal attribute argument count mismatch" expr.origin
        for arg in args do
          require (arg.type == Builtin.time && arg.staticness != .dynamic)
            "signal attribute requires a static time" arg.origin
          if let some (.number n) := staticValue library arg then
            require (n ≥ 0) "negative signal attribute time" arg.origin
      else if ["left", "right", "high", "low", "length", "ascending"].contains name then
        let boundType ← match shape with
          | .array indices _ =>
            require (args.length ≤ 1 && args.all (·.type == Builtin.integer)) "array attribute dimension argument mismatch" expr.origin
            let dimension ← match args with
              | [] => pure 0
              | [arg] =>
                let some n := staticValue library arg >>= rank? | errorAt expr.origin .invalidCore "array attribute dimension is not static"
                require (n > 0 && n ≤ indices.length) "array attribute dimension out of range" expr.origin
                pure (n.toNat-1)
              | _ => errorAt expr.origin .invalidCore "too many array attribute arguments"
            pure (← getSubtype library indices[dimension]!).base
          | _ =>
            require (scalar library context.base && name != "length" && args.isEmpty) "invalid scalar bound attribute" expr.origin
            pure context.base
        require (expr.type == (if name == "length" then Builtin.integer else if name == "ascending" then Builtin.boolean else boundType)) "bound attribute result mismatch" expr.origin
      else if ["pos", "val", "succ", "pred", "leftof", "rightof", "image", "value"].contains name then
        let .subtype _ := base | errorAt expr.origin .invalidCore "function attribute requires a subtype prefix"
        require (scalar library context.base && (["image", "value"].contains name || discrete library context.base || (shape matches .physical _))) "function attribute prefix mismatch" expr.origin
        let valid (arg : Expr) := if name == "val" then integral library arg.type
          else arg.type == (if name == "value" then Builtin.string else context.base)
        require (args.length == 1 && args.all valid) "function attribute argument mismatch" expr.origin
        require (expr.type == (if name == "pos" then Builtin.integer else if name == "image" then Builtin.string else context.base)) "function attribute result mismatch" expr.origin
      else errorAt expr.origin .invalidCore "unrecognized analyzed attribute"
    | .allocate sid initial =>
      let .access designated := type.shape | errorAt expr.origin .invalidCore "allocator has non-access type"
      require ((← getSubtype library designated).base == (← getSubtype library sid).base) "allocator designated type mismatch" expr.origin
      if let some value := initial then
        validateExpression library fuel value
        require (value.type == (← getSubtype library sid).base) "allocator initialization/type mismatch" expr.origin
    if let some sid := expr.subtype then
      if let some value := staticValue library expr then require (valueFits library (← getSubtype library sid) value) "static value violates expression subtype" expr.origin

/-- Validate analyzed declaration/type tables. Statement bodies may remain pending. -/
def validateLibrary (library : Library) : Result Unit := do
  library.index.validate
  library.names.validate
  if let some scope := library.logicScope then
    let some pkg := library.index.logicPackage? | errorAt {} .invalidCore "missing IEEE package"
    require ((← library.names.getDeclaration pkg).memberScope == some scope &&
      library.index.units.any (fun unit => unit.kind == .packageBody &&
        library.index.isLogicBody unit.origin.source unit.primary)) "invalid IEEE body link"
  if let some scope := library.numericScope then
    let some pkg := library.index.numericPackage? | errorAt {} .invalidCore "missing numeric package"
    require ((← library.names.getDeclaration pkg).memberScope == some scope &&
      library.index.units.any (fun unit => unit.kind == .packageBody &&
        library.index.isNumericBody unit.origin.source unit.primary)) "invalid numeric body link"
  if let some scope := library.numericBitScope then
    let some pkg := library.index.numericBitPackage? | errorAt {} .invalidCore "missing NUMERIC_BIT"
    require ((← library.names.getDeclaration pkg).memberScope == some scope &&
      library.index.units.any (fun unit => unit.kind == .packageBody &&
        library.index.isNumericBitBody unit.origin.source unit.primary)) "invalid NUMERIC_BIT body link"
  if let some scope := library.mathRealScope then
    let some pkg := library.index.mathRealPackage? | errorAt {} .invalidCore "missing MATH_REAL"
    require ((← library.names.getDeclaration pkg).memberScope == some scope &&
      library.index.units.any (fun unit => unit.kind == .packageBody &&
        library.index.isMathRealBody unit.origin.source unit.primary)) "invalid MATH_REAL body link"
  unless library.fixedScopes.isEmpty do
    let some template := library.index.fixedTemplate? | errorAt {} .invalidCore "missing fixed package"
    require (library.index.units.any (fun unit => unit.kind == .packageBody &&
      library.index.isFixedBody unit.origin.source unit.primary)) "invalid fixed-point body link"
    for scope in library.fixedScopes do
      require ((← library.names.getDeclaration template).memberScope == some scope ||
        library.index.packageLinks.any (fun link => link.specialized && link.template == template &&
          library.names.declarations[link.declaration.index]?.any (·.memberScope == some scope)))
        "unrelated package linked to the fixed-point evaluator"
  unless library.floatScopes.isEmpty do
    let some template := library.index.floatTemplate? | errorAt {} .invalidCore "missing float package"
    require (library.index.units.any (fun unit => unit.kind == .packageBody &&
      library.index.isFloatBody unit.origin.source unit.primary)) "invalid floating-point body link"
    for scope in library.floatScopes do
      require ((← library.names.getDeclaration template).memberScope == some scope ||
        library.index.packageLinks.any (fun link => link.specialized && link.template == template &&
          library.names.declarations[link.declaration.index]?.any (·.memberScope == some scope)))
        "unrelated package linked to the floating-point evaluator"
  require (library.bindings.size == library.names.declarations.size) "binding table size mismatch"
  for n in [:library.types.size] do
    let type := library.types[n]!
    require (noValueCycle library (library.types.size+1) [] ⟨n⟩) "recursive composite type without an access boundary"
    require ((← getSubtype library type.firstSubtype).base == ⟨n⟩ && (← getSubtype library type.baseSubtype).base == ⟨n⟩) "first subtype has different nominal identity"
    match type.shape with
    | .protected_ members implementation =>
      for scope in [members, implementation] do
        require (library.names.scopes[scope.index]?.any (·.kind == .protected_)) "invalid protected region"
    | .interface_ => pure ()
    | .incomplete => errorAt {} .invalidCore "uncompleted semantic type"
    | .enumeration literals => require (!literals.isEmpty && (literals.map (·.key)).eraseDups.length == literals.length) "invalid enumeration literals"
    | .integer | .real | .universalInteger | .universalReal => pure ()
    | .physical units =>
      for unit in units do
        require (unit.scale > 0 && unit.scale.den == 1) "invalid physical unit scale"
        let .unit owner scale ← getBinding library unit.declaration | errorAt {} .invalidCore "physical unit declaration has no binding"
        require (owner == ⟨n⟩ && scale == unit.scale) "physical unit owner/scale mismatch"
    | .array indices element =>
      require (!indices.isEmpty) "array has no index dimensions"
      for sid in indices do require (discrete library (← getSubtype library sid).base) "non-discrete array index type"
      let _ ← getSubtype library element
      pure ()
    | .record fields =>
      require (!fields.isEmpty) "empty record type"
      require ((fields.map Prod.fst).eraseDups.length == fields.length) "duplicate record fields"
      for (field,sid) in fields do
        let .object object ← getBinding library field | errorAt {} .invalidCore "record field has no object binding"
        require (object.class_ == .field && object.subtype == sid) "record field/subtype mismatch"
    | .access sid | .file sid => let _ ← getSubtype library sid; pure ()
  for subtype in library.subtypes do
    let type ← getType library subtype.base
    if let some sid := subtype.element then
      let .array _ child := type.shape | errorAt {} .invalidCore "element constraint on non-array"
      require ((← getSubtype library child).base == (← getSubtype library sid).base)
        "array constraint changes element type"
    if let some sid := subtype.designated then
      let .access parent := type.shape | errorAt {} .invalidCore "designated constraint on non-access type"
      require ((← getSubtype library parent).base == (← getSubtype library sid).base) "invalid access constraint"
    if let some mark := subtype.mark then
      require ((← getSubtype library mark).base == subtype.base) "subtype mark has another base type"
    if let some resolution := subtype.resolution then validateResolution library 1024 subtype.base resolution
    match subtype.constraint with
    | .none => pure ()
    | .scalar range =>
      let boundsCompatible := range.left.type == subtype.base ||
        (integral library subtype.base && integral library range.left.type) ||
        ((numeric library subtype.base && !integral library subtype.base) && numeric library range.left.type) ||
        (match type.shape with | .physical _ => integral library range.left.type | _ => false)
      require (scalar library subtype.base && range.left.type == range.right.type && boundsCompatible) "invalid scalar constraint"
      validateExpression library 1024 range.left
      validateExpression library 1024 range.right
    | .array ranges =>
      let .array indices _ := type.shape | errorAt {} .invalidCore "array constraint on non-array"
      require (ranges.length == indices.length) "array constraint dimension mismatch"
      for (range,index) in ranges.zip indices do
        if let some range := range then
          validateExpression library 1024 range.left
          validateExpression library 1024 range.right
          require (range.left.type == range.right.type && (range.left.type == (← getSubtype library index).base || (range.left.type == Builtin.universalInteger && integral library (← getSubtype library index).base))) "array constraint bound/type mismatch"
    | .record fields =>
      let .record declared := type.shape | errorAt {} .invalidCore "record constraint on non-record"
      require (declared.map Prod.fst == fields.map Prod.fst) "record constraint changes field order"
      for ((_, original), (_, constrained)) in declared.zip fields do
        require ((← getSubtype library original).base == (← getSubtype library constrained).base)
          "record constraint changes field type"
  for n in [:library.bindings.size] do
    let d := library.names.declarations[n]!
    require (d.signature != .pending) "unresolved overload profile in typed library" d.origin
    if d.kind == .overloadAlias || d.kind == .alias_ then
      unless (← getBinding library ⟨n⟩) matches .alias_ _ | .arrayAlias _ do
        errorAt d.origin .invalidCore "missing alias binding"
    if let some binding := library.bindings[n]! then
      match binding with
      | .subtype sid => let _ ← getSubtype library sid; pure ()
      | .object object =>
        let subtype ← getSubtype library object.subtype
        if let some opening := object.opening then
          require (object.class_ == .file && opening.name.type == Builtin.string) "invalid file opening" d.origin
          validateExpression library 1024 opening.mode
          validateExpression library 1024 opening.name
        if let some initial := object.initial then
          validateExpression library 1024 initial
          require (initial.type == subtype.base) "initializer/object type mismatch" initial.origin
          if let some value := staticValue library initial then require (valueFits library subtype value) "initializer violates object subtype" initial.origin
      | .enumeration type position => require (valueHasType library 1024 type (.enumeration position)) "invalid enumeration binding" d.origin
      | .unit type _ => let .physical _ := (← getType library type).shape | errorAt d.origin .invalidCore "unit has non-physical type"
      | .arrayAlias view =>
        require (d.kind == .alias_ && (denotedObject view).isSome && staticName 1024 view)
          "invalid array alias" d.origin
        validateExpression library 1024 view
      | .alias_ target =>
        let original ← library.names.getDeclaration target
        let binding ← getBinding library target
        require (d.signature == original.signature) "alias profile differs from its target" d.origin
        match d.signature, binding with
        | .resolved profile, .callable _ | .resolved profile, .enumeration .. =>
          require (d.kind == .overloadAlias && d.overloadTarget == some target &&
            d.name.acceptsAlias original.kind profile.parameters.length) "invalid overload alias" d.origin
        | .ordinary, .object _ | .ordinary, .subtype _ | .ordinary, .unit .. =>
          require (d.kind == .alias_ && d.name.acceptsAlias original.kind 0) "invalid alias" d.origin
        | _, _ => errorAt d.origin .invalidCore "alias must refer directly to a compatible entity"
      | .callable signature =>
        if d.signature == .disabled then continue
        let .resolved profile := d.signature | errorAt d.origin .invalidCore "callable has no resolved profile"
        require (signature.parameters.length == profile.parameters.length) "signature/profile arity mismatch" d.origin
        for (formal,type) in signature.parameters.zip profile.parameters do
          require ((← getSubtype library formal.subtype).base == type) "signature/profile parameter mismatch" d.origin
          if let some initial := formal.defaultValue then validateExpression library 1024 initial
        let result ← signature.result.mapM fun sid => return (← getSubtype library sid).base
        require (result == profile.result) "signature/profile result mismatch" d.origin
        if let some op := signature.primitive then
          let implicit := library.index.implicitOperators.any (·.declaration.index == n)
          require (implicit || library.mathRealScope == some d.scope || library.logicScope == some d.scope || library.numericScope == some d.scope ||
            library.numericBitScope == some d.scope || library.fixedScopes.contains d.scope || library.floatScopes.contains d.scope ||
            !library.index.declarations.any (·.declaration.index == n)) "user function has a primitive body" d.origin
          let spelling := match d.name with | .operatorSymbol op => op | .identifier i => i.key | _ => ""
          require (op == spelling) "primitive binding differs from its declaration name" d.origin
          if environmentProcedure library ⟨n⟩ then
            require (result.isNone && !signature.pure_ && (profile.parameters.isEmpty || profile.parameters == [Builtin.integer])) "invalid STD.ENV procedure signature" d.origin
          else
            let some result := result | errorAt d.origin .invalidCore "primitive has no result"
            require (library.mathRealScope == some d.scope || library.fixedScopes.contains d.scope || library.floatScopes.contains d.scope || primitiveSignature library op profile.parameters result) s!"invalid primitive declaration signature {op} {repr profile.parameters} → {repr result}" d.origin
  for unit in library.pendingBodies do require (unit.index < library.index.units.size) "invalid pending body reference"

/-- Acceptance proves these stage-specific invariants, not full VHDL legality. -/
def WellTyped (library : Library) : Prop := validateLibrary library = .ok ()
structure CheckedLibrary where
  library : Library
  wellTyped : WellTyped library

def checkLibrary (library : Library) : Result CheckedLibrary :=
  match proof : validateLibrary library with
  | .ok () => .ok ⟨library, proof⟩
  | .error diagnostics => .error diagnostics

end LeanVHDL.ResolvedCore.Semantic
