/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.Standard.Floating.Operations
import LeanVHDL.Standard.MathReal

/-!
# Static expression evaluation

The static evaluator computes values and bounds that are known during source analysis. It
handles predefined operations, composite selections and supported attributes, and checks
values against subtype constraints.

`staticValue` returns an optional value so callers can retain an expression when evaluation
depends on a later stage.
-/

namespace LeanVHDL.ResolvedCore.Semantic

/-- A name whose selected leaves can be fixed before simulation begins. -/
def staticName : Nat → Expr → Bool
  | 0, _ => false
  | fuel+1, expression => match expression.term with
    | .reference _ => true
    | .arrayView _ value | .checkSubtype _ value | .field value _ => staticName fuel value
    | .index value indices => staticName fuel value && indices.all (·.staticness != .dynamic)
    | .slice value range => staticName fuel value && range.left.staticness != .dynamic && range.right.staticness != .dynamic
    | _ => false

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

/-- Bounded, total static evaluation. Generic defaults are never substituted for generic actuals. -/
def staticValue (library : Library) (expression : Expr) : Option Value :=
  let typed := fun (type : TypeId) (result : Option Value) =>
    result.bind fun v => (Binary64.typed library type v).toOption
  let rec evaluate : Nat → Expr → Option Value
    | 0, _ => none
    | fuel+1, expression => typed expression.type do
      match expression.term with
      | .literal value => return value
      | .reference id =>
        match library.bindings[id.index]?.bind (fun x => x) with
        | some (.enumeration _ n) => return .enumeration n
        | some (.unit _ scale) => return .number scale
        | some (.object object) =>
          if object.class_ != .constant then none else evaluate fuel (← object.initial)
        | _ => none
      | .call (.primitive operator) args =>
        evalOperation library operator (operationDomain args expression.type) expression.type
          (← args.mapM (evaluate fuel))
      | .call (.declaration id) args =>
        let some (.callable signature) := library.bindings[id.index]?.bind (fun x => x) | none
        let operator ← signature.primitive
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
        evalOperation library operator (operationDomain args expression.type) expression.type
          (← args.mapM (evaluate fuel))
      | .qualify _ value | .arrayView _ value | .checkSubtype _ value => evaluate fuel value
      | .convert target value => return convertValue library target (← evaluate fuel value)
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
        if ["pos", "val", "succ", "pred", "leftof", "rightof"].contains name then
          let [arg] := argValues | none
          let position ← rank? arg
          let ascending := match subtype.constraint with | .scalar r => r.direction == .to | _ => true
          let next := if name == "succ" || (name == "rightof" && ascending) || (name == "leftof" && !ascending) then position+1
            else if name == "pred" || name == "leftof" || name == "rightof" then position-1 else position
          if name == "pos" then return .number (Rat.ofInt position)
          match (library.types[subtype.base.index]?).map NominalType.shape with
          | some (.enumeration literals) =>
            if next < 0 || next ≥ literals.length then none else return .enumeration next.toNat
          | some .integer => return .number (Rat.ofInt next)
          | _ => none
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
      let rank : Value → Option Rat
        | .number n => some n | .enumeration n => some (Rat.ofInt n) | _ => none
      let own := match subtype.constraint with
        | .none => true
        | .scalar range =>
          match rank value, staticValue library range.left >>= rank, staticValue library range.right >>= rank with
          | some v, some a, some b => if range.direction == .to then a ≤ v && v ≤ b else b ≤ v && v ≤ a
          | _, _, _ => true
        | .array [some range] => match value, rangeLength library range with
          | .array values, some length => values.length == length | _, _ => true
        | _ => true
      own && match (library.types[subtype.base.index]?).map NominalType.shape, value with
      | some (.array _ sid), .array values =>
        (library.subtypes[sid.index]?).any (fun s => values.all (fits fuel s))
      | some (.record fields), .record values => fields.length == values.length &&
        (fields.zip values).all (fun ((_,sid),v) => (library.subtypes[sid.index]?).any (fun s => fits fuel s v))
      | _, _ => true
  fits 1024 subtype value

end LeanVHDL.ResolvedCore.Semantic
