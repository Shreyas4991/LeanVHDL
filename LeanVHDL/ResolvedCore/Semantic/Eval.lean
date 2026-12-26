/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.Standard.Floating.Operations
import LeanVHDL.Standard.MathReal
import LeanVHDL.Standard.ScalarText

/-!
# Static expression evaluation

The static evaluator computes values and bounds that are known during source analysis. It
handles predefined operations, composite selections and supported attributes, and checks
values against subtype constraints.

`staticValue` returns an optional value so callers can retain an expression when evaluation
depends on a later stage.
-/

namespace LeanVHDL.ResolvedCore.Semantic

/-- Evaluate a predefined call with its resolved nominal argument type.
Scalar conversions need the original enumeration literals or unit table. -/
def evalPredefined (library : Library) (operator : String) (domain result : TypeId)
    (operands : List Value) : Option Value :=
  if operator == "to_string" && result == Builtin.string then do
    if scalar library domain then return ← ScalarText.toStringValue library domain operands
    if let some entries := characterArray? library domain then
      let [.array values] := operands | none
      let chars ← values.mapM fun v => do
        let .enumeration i := v | none
        let .characterLiteral c ← entries[i]? | none
        return Value.enumeration c.toNat
      return .array chars
    evalOperation library operator domain result operands
  else evalOperation library operator domain result operands

/-- Scalar attributes that take a value, rather than a dimension. -/
def scalarArgumentAttribute (name : String) : Bool :=
  ["image", "value", "pos", "val", "succ", "pred", "leftof", "rightof"].contains name

/-- The evaluated constraint of a scalar prefix. The declared order
determines LEFTOF and RIGHTOF even when the bounds are equal. -/
structure ScalarInterval where
  /-- Value at the left endpoint of the range. -/
  left : Value
  /-- Value at the right endpoint of the range. -/
  right : Value
  /-- Order of the range as written in the subtype declaration. -/
  direction : Direction

/-- Compare positions for discrete types and exact values for real types.
A null range has no members. -/
def ScalarInterval.contains (range : ScalarInterval) (value : Value) : Bool :=
  let position : Value → Option Rat
    | .number n => some n
    | .enumeration n => some (Rat.ofInt n)
    | _ => none
  match position value, position range.left, position range.right with
  | some v, some a, some b =>
    if range.direction == .to then a ≤ v && v ≤ b else b ≤ v && v ≤ a
  | _, _, _ => false

/-- Apply the prefix constraint to the argument of IMAGE and POS, to
the result of VALUE and VAL, and to both ends of a discrete step (§16.2).
The surrounding expression can have a wider subtype than the prefix. -/
def scalarAttribute (library : Library) (type : TypeId) (range : Option ScalarInterval)
    (name : String) (arg : Value) : Option Value := do
  let allowed (v : Value) := range.all (·.contains v)
  unless name == "val" || name == "value" do guard (allowed arg)
  if name == "image" then return ScalarText.encode (← ScalarText.image library type arg)
  if name == "value" then
    let value ← ScalarText.value library type arg
    guard (allowed value)
    return value
  let position ← rank? arg
  if name == "pos" then return .number (Rat.ofInt position)
  let ascending := range.all (·.direction == .to)
  let next ← match name with
    | "val" => pure position
    | "succ" => pure (position + 1)
    | "pred" => pure (position - 1)
    | "leftof" => pure (if ascending then position - 1 else position + 1)
    | "rightof" => pure (if ascending then position + 1 else position - 1)
    | _ => none
  let result ← match (← library.types[type.index]?).shape with
    | .enumeration literals => do
      guard (0 ≤ next && next < literals.length)
      pure (Value.enumeration next.toNat)
    | .integer | .physical _ => pure (Value.number (Rat.ofInt next))
    | _ => none
  guard (allowed result)
  return result

/-- All indices and slice endpoints must meet the staticness required
by their use site. A field selection adds no expression of its own. -/
private def staticSelection (accept : Staticness → Bool) : Nat → Expr → Bool
  | 0, _ => false
  | fuel+1, expression => match expression.term with
    | .reference _ => true
    | .arrayView _ value | .checkSubtype _ value | .field value _ => staticSelection accept fuel value
    | .index value indices => staticSelection accept fuel value && indices.all (accept ·.staticness)
    | .slice value range => staticSelection accept fuel value &&
        accept range.left.staticness && accept range.right.staticness
    | _ => false

/-- A name whose selected leaves can be fixed before simulation begins. -/
def staticName : Nat → Expr → Bool := staticSelection (· != .dynamic)

/-- Individual formal designators require locally static selectors (§6.5.7.1). -/
def locallyStaticName : Nat → Expr → Bool := staticSelection (· == .local)

/-- Flatten nested groups of individual actuals in formal position order.
An array slice remains one name, regardless of its width. -/
partial def actualParts (actual : Expr) : List Expr :=
  match actual.term with
  | .aggregate items => items.flatMap fun item => actualParts item.value
  | _ => [actual]

/-- A selection beyond a dereference denotes a variable in its own right.
The access value itself need not be a writable name. -/
partial def designatesVariable (expr : Expr) : Bool :=
  match expr.term with
  | .dereference _ => true
  | .arrayView _ e | .checkSubtype _ e | .field e _ | .index e _ | .slice e _ => designatesVariable e
  | _ => false

/-- Root object of a name/view. Explicit qualification and conversion are values,
so they do not satisfy signal/variable/file formal requirements. -/
def denotedObject (expression : Expr) : Option DeclId :=
  let rec walk : Nat → Expr → Option DeclId
    | 0, _ => none
    | fuel+1, expr => match expr.term with
      | .reference id => some id
      | .arrayView _ value | .checkSubtype _ value | .field value _ | .index value _ | .slice value _ => walk fuel value
      | _ => none
  walk 1024 expression

def attributeSubtype (library : Library) (base : AttributePrefix) : Option Subtype := do
  match base with
  | .subtype sid => library.subtypes[sid.index]?
  | .value expression =>
    let sid ← expression.subtype.orElse fun _ => (library.types[expression.type.index]?).map NominalType.firstSubtype
    library.subtypes[sid.index]?

/-- Preserve a scalar check when folding an enclosing expression. Unknown
bounds defer the entire operation to the instance or process evaluator. -/
private def staticScalarCheck (library : Library) (read : Expr → Option Value)
    (sid : SubtypeId) (value : Value) : Option Value := do
  let subtype ← library.subtypes[sid.index]?
  if let .scalar range := subtype.constraint then
    let interval := ScalarInterval.mk (← read range.left) (← read range.right) range.direction
    guard (interval.contains value)
  return value

/-- Bounded, total static evaluation. Generic defaults are never substituted for generic actuals. -/
def staticValue (library : Library) (expression : Expr) : Option Value :=
  let typed := fun (type : TypeId) (result : Option Value) =>
    result.bind fun v => (Binary64.typed library type v).toOption
  let rec evaluate : Nat → Expr → Option Value
    | 0, _ => none
    | fuel+1, expression => typed expression.type do
      match expression.term with
      | .literal value => return value
      | .nameOf .. => none
      | .reference id =>
        match library.bindings[id.index]?.bind (fun x => x) with
        | some (.enumeration _ n) => return .enumeration n
        | some (.unit _ scale) => return .number scale
        | some (.object object) =>
          if object.class_ != .constant then none else evaluate fuel (← object.initial)
        | _ => none
      | .call (.primitive operator) args =>
        evalPredefined library operator (operationDomain args expression.type) expression.type
          (← args.mapM (evaluate fuel))
      | .call (.declaration id) args =>
        let some (.callable signature) := library.bindings[id.index]?.bind (fun x => x) | none
        let operator ← signature.primitive
        if isExtremum operator && library.names.declarations[id.index]!.predefined then
          let values ← args.mapM (evaluate fuel)
          if let [.array []] := values then
            let (sid, attr) ← extremumIdentity? library operator (← args.head?).type
            return ← evaluate fuel {expression with term := .attribute_ (.subtype sid) attr []}
          return ← evalOperation library operator (operationDomain args expression.type) expression.type values
        if operator == "&" then
          return ← concatenate expression.type args (← args.mapM (evaluate fuel))
        if MathReal.owns library id then
          let first ← args.head?
          let out ← (MathReal.evaluate operator first.type (← args.mapM (evaluate fuel))).toOption
          guard out.message.isNone
          return .number out.value
        if library.floatScopes.contains library.names.declarations[id.index]!.scope &&
            operator != "&" then return ← none
        -- Fixed-point operators require exponents and the enclosing package
        -- instance. Folding the raw bits as an ordinary array loses both.
        if library.fixedScopes.contains library.names.declarations[id.index]!.scope &&
            operator != "&" then
          if operator.endsWith "_high" || operator.endsWith "_low" then
            let inputs ← args.mapM fun arg => do
              return {type := arg.type, value := ← evaluate fuel arg : Fixed.Input}
            return (← (Fixed.query operator inputs).toOption).value
          none
        -- A search needs the actual bounds, available during elaboration.
        if ["find_leftmost", "find_rightmost"].contains operator then return ← none
        evalPredefined library operator (operationDomain args expression.type) expression.type
          (← args.mapM (evaluate fuel))
      | .arrayView _ value => evaluate fuel value
      | .qualify sid value | .checkSubtype sid value =>
        staticScalarCheck library (evaluate fuel) sid (← evaluate fuel value)
      | .convert target value =>
        let converted := convertValue library target (← evaluate fuel value)
        let some sid := expression.subtype | return converted
        staticScalarCheck library (evaluate fuel) sid converted
      | .aggregate items =>
        match (library.types[expression.type.index]?).map NominalType.shape with
          | some (.record _) => return .record (← items.mapM (fun item => evaluate fuel item.value))
          | some (.array indices _) =>
            if indices.length > 1 || items.any (fun item => !item.choices.isEmpty || item.value.type == expression.type) then none
            else return .array (← items.mapM (fun item => evaluate fuel item.value))
          | _ => none
      | .field record field =>
        let .record fields ← evaluate fuel record | none
        let some (.record descriptors) := (library.types[record.type.index]?).map NominalType.shape | none
        let (_, position) ← descriptors.zipIdx.find? (fun ((id,_),_) => id == field)
        fields[position]?
      | .slice array range =>
        let .array values ← evaluate fuel array | none
        let sourceSubtype ← expressionSubtype library array
        let .array [some sourceRange] := sourceSubtype.constraint | none
        let sourceLeft ← rank? (← evaluate fuel sourceRange.left)
        let left ← rank? (← evaluate fuel range.left)
        let right ← rank? (← evaluate fuel range.right)
        let length := (if range.direction == .to then right-left+1 else left-right+1).toNat
        if length > 100000 then none else pure ()
        let mut selected := []
        for n in [:length] do
          let index := if range.direction == .to then left+n else left-n
          let offset := if sourceRange.direction == .to then index-sourceLeft else sourceLeft-index
          if offset < 0 then none else pure ()
          selected := selected ++ [← values[offset.toNat]?]
        return .array selected
      | .attribute_ base name args =>
        let subtype ← attributeSubtype library base
        let argValues ← args.mapM (evaluate fuel)
        if scalarArgumentAttribute name then
          let [arg] := argValues | none
          let range ← match subtype.constraint with
            | .scalar r => do
              let left ← evaluate fuel r.left
              let right ← evaluate fuel r.right
              pure (some (ScalarInterval.mk left right r.direction))
            | _ => pure none
          return ← scalarAttribute library subtype.base range name arg
        let range ← match subtype.constraint with
          | .scalar range => some range
          | .array ranges => do
            let dimension ← match argValues with
              | [] => some 0 | [value] => do let n ← rank? value; if n ≤ 0 then none else some (n.toNat-1)
              | _ => none
            ranges[dimension]?.join
          | .none => match (library.types[subtype.base.index]?).map NominalType.shape with
            | some (.enumeration literals) => some {
                left := {type := subtype.base, term := .literal (.enumeration 0), staticness := .local},
                right := {type := subtype.base, term := .literal (.enumeration (literals.length-1)), staticness := .local}, direction := .to}
            | _ => none
          | _ => none
        let left ← evaluate fuel range.left
        let right ← evaluate fuel range.right
        if name == "ascending" then return boolValue (range.direction == .to)
        if name == "left" then return left
        if name == "right" then return right
        if name == "low" then return (if range.direction == .to then left else right)
        if name == "high" then return (if range.direction == .to then right else left)
        if name == "length" then
          let a ← rank? left; let b ← rank? right
          return .number (Rat.ofInt (if range.direction == .to then b-a+1 else a-b+1).toNat)
        none
      | .index array indices =>
        let [index] := indices | none
        let .array values ← evaluate fuel array | none
        let index ← rank? (← evaluate fuel index)
        let subtype ← expressionSubtype library array
        let .array [some range] := subtype.constraint | none
        let left ← rank? (← evaluate fuel range.left)
        let offset := if range.direction == .to then index-left else left-index
        if offset < 0 then none else values[offset.toNat]?
      | _ => none
  evaluate 1024 expression
where
  expressionSubtype (library : Library) (expression : Expr) : Option Subtype := do
    let id ← expression.subtype.orElse fun _ => (library.types[expression.type.index]?).map (·.firstSubtype)
    library.subtypes[id.index]?

def rangeLength (library : Library) (range : DiscreteRange) : Option Nat := do
  let left ← rank? (← staticValue library range.left)
  let right ← rank? (← staticValue library range.right)
  return (if range.direction == .to then right-left+1 else left-right+1).toNat

/-- Constraint checks recurse through record fields and array elements. Symbolic
constraints are retained for elaboration/runtime when no static value is known. -/
def valueFits (library : Library) (subtype : Subtype) (value : Value) : Bool :=
  let rec fits : Nat → Subtype → Value → Bool
    | 0, _, _ => false
    | fuel+1, subtype, value =>
      let own := match subtype.constraint with
        | .none => true
        | .scalar range =>
          match staticValue library range.left, staticValue library range.right with
          | some a, some b => ScalarInterval.contains ⟨a, b, range.direction⟩ value
          | _, _ => true
        | .array [some range] => match value, rangeLength library range with
          | .array values, some length => values.length == length | _, _ => true
        | _ => true
      own && match (library.types[subtype.base.index]?).map (fun t => subtype.shape t.shape), value with
      | some (.array _ sid), .array values =>
        (library.subtypes[sid.index]?).any (fun s => values.all (fits fuel s))
      | some (.record fields), .record values => fields.length == values.length &&
        (fields.zip values).all (fun ((_,sid),v) => (library.subtypes[sid.index]?).any (fun s => fits fuel s v))
      | _, _ => true
  fits 1024 subtype value

end LeanVHDL.ResolvedCore.Semantic
