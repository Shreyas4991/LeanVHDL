/-
Copyright (c) 2026 CircleanN Authors.
Authors: CircleanN Authors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Model

namespace LeanVHDL.ResolvedCore.Semantic

/-- Numeric category; nominal identity is still checked separately. -/
def numeric (library : Library) (id : TypeId) : Bool :=
  match (library.types[id.index]?).map NominalType.shape with
  | some .integer | some .real | some .universalInteger | some .universalReal => true
  | _ => false

def integral (library : Library) (id : TypeId) : Bool :=
  match (library.types[id.index]?).map NominalType.shape with
  | some .integer | some .universalInteger => true | _ => false

def discrete (library : Library) (id : TypeId) : Bool :=
  integral library id || match (library.types[id.index]?).map NominalType.shape with
    | some (.enumeration _) => true | _ => false

def scalar (library : Library) (id : TypeId) : Bool :=
  numeric library id || discrete library id || match (library.types[id.index]?).map NominalType.shape with
    | some (.physical _) => true | _ => false

def rank? : Value → Option Int
  | .number n => if n.den == 1 then some n.num else none
  | .enumeration n => some n | _ => none

def boolValue (value : Bool) : Value := .enumeration (if value then 1 else 0)

/-- Root object of a name/view. Explicit qualification and conversion are values,
so they do not satisfy signal/variable/file formal requirements. -/
def denotedObject (expression : Expr) : Option DeclId :=
  let rec walk : Nat → Expr → Option DeclId
    | 0, _ => none
    | fuel+1, expr => match expr.term with
      | .reference id => some id
      | .checkSubtype _ value | .field value _ | .index value _ | .slice value _ => walk fuel value
      | _ => none
  walk 1024 expression

def attributeSubtype (library : Library) (base : AttributePrefix) : Option Subtype := do
  match base with
  | .subtype sid => library.subtypes[sid.index]?
  | .value expression =>
    let sid ← expression.subtype.orElse fun _ => (library.types[expression.type.index]?).map NominalType.firstSubtype
    library.subtypes[sid.index]?

private def evalNumeric (operator : String) (values : List Value) : Option Value :=
  match operator, values with
  | "+", [.number a] => some (.number a)
  | "-", [.number a] => some (.number (-a))
  | "abs", [.number a] => some (.number (if a < 0 then -a else a))
  | "+", [.number a, .number b] => some (.number (a+b))
  | "-", [.number a, .number b] => some (.number (a-b))
  | "*", [.number a, .number b] => some (.number (a*b))
  | "/", [.number a, .number b] => if b == 0 then none else some (.number (a/b))
  | "mod", [.number a, .number b] =>
    if a.den != 1 || b.den != 1 || b == 0 then none
    else some (.number (Rat.ofInt (a.num - b.num * (a/b).floor)))
  | "rem", [.number a, .number b] =>
    if a.den != 1 || b.den != 1 || b == 0 then none
    else some (.number (Rat.ofInt (a.num.tmod b.num)))
  | "**", [.number a, .number b] =>
    if b.den != 1 || b.num.natAbs > 10000 then none
    else if b.num < 0 then if a == 0 then none else some (.number (1 / a^b.num.natAbs))
    else some (.number (a^b.num.toNat))
  | "<", [.number a, .number b] => some (boolValue (a < b))
  | "<=", [.number a, .number b] => some (boolValue (a ≤ b))
  | ">", [.number a, .number b] => some (boolValue (a > b))
  | ">=", [.number a, .number b] => some (boolValue (a ≥ b))
  | _, _ => none

private def evalLogic (type : TypeId) (operator : String) (values : List Value) : Option Value := do
  let bits ← values.mapM fun | .enumeration p => some p | _ => none
  if type == Builtin.logic then
    let bits ← bits.mapM (fun p => Logic.all[p]?)
    let result ← match operator, bits with
      | "not", [a] => some a.not
      | "and", [a,b] => some (a.and b) | "nand", [a,b] => some (a.and b).not
      | "or", [a,b] => some (a.or b) | "nor", [a,b] => some (a.or b).not
      | "xor", [a,b] => some (a.xor b) | "xnor", [a,b] => some (a.xor b).not
      | _ , _ => none
    return .enumeration ((Logic.all.zipIdx.find? (fun (l, _) => l == result)).getD (.x, 1)).2
  else if type == Builtin.bit || type == Builtin.boolean then
    match operator, bits with
    | "not", [a] => return boolValue (a == 0)
    | "and", [a,b] => return boolValue (a == 1 && b == 1)
    | "nand", [a,b] => return boolValue (!(a == 1 && b == 1))
    | "or", [a,b] => return boolValue (a == 1 || b == 1)
    | "nor", [a,b] => return boolValue (!(a == 1 || b == 1))
    | "xor", [a,b] => return boolValue (a != b)
    | "xnor", [a,b] => return boolValue (a == b)
    | _, _ => none
  else none

/-- Pure predefined operations; history-dependent operations intentionally have no static value. -/
def evalOperation (library : Library) (operator : String) (domain result : TypeId)
    (values : List Value) : Option Value := do
  if operator == "=" || operator == "/=" then
    let [a,b] := values | none
    return boolValue (if operator == "=" then a == b else a != b)
  if operator == "resolved" then
    let [.array values] := values | none
    let logic ← values.mapM fun | .enumeration p => Logic.all[p]? | _ => none
    let resolved := Logic.resolve logic
    return .enumeration (Logic.all.zipIdx.find? (fun (l,_) => l == resolved) |>.getD (.x,1)).2
  if let some (.array _ element) := (library.types[domain.index]?).map NominalType.shape then
    if ["not", "and", "or", "nand", "nor", "xor", "xnor"].contains operator then
      let elementType ← (library.subtypes[element.index]?).map Subtype.base
      match values with
      | [.array a] => return .array (← a.mapM (fun v => evalLogic elementType operator [v]))
      | [.array a, .array b] =>
        if a.length != b.length then none
        else return .array (← (a.zip b).mapM (fun (a,b) => evalLogic elementType operator [a,b]))
      | _ => none
  if let some value := evalLogic domain operator values then return value
  if let some (.number n) := evalNumeric operator values then
    return .number (if integral library result && operator == "/" then Rat.ofInt (n.num.tdiv n.den) else n)
  if let some value := evalNumeric operator values then return value
  match operator, values with
  | "<", [.enumeration a, .enumeration b] => return boolValue (a < b)
  | "<=", [.enumeration a, .enumeration b] => return boolValue (a ≤ b)
  | ">", [.enumeration a, .enumeration b] => return boolValue (a > b)
  | ">=", [.enumeration a, .enumeration b] => return boolValue (a ≥ b)
  | "&", [.array a, .array b] => return .array (a ++ b)
  | "&", [.array a, b] => return .array (a ++ [b])
  | "&", [a, .array b] => return .array (a :: b)
  | "&", [a,b] => return .array [a,b]
  | _, _ => none

/-- Bounded, total static evaluation. Generic defaults are never substituted for generic actuals. -/
def staticValue (library : Library) (expression : Expr) : Option Value :=
  let rec evaluate : Nat → Expr → Option Value
    | 0, _ => none
    | fuel+1, expression => do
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
        evalOperation library operator ((args.head?).map (·.type) |>.getD expression.type) expression.type
          (← args.mapM (evaluate fuel))
      | .call (.declaration id) args =>
        let some (.callable signature) := library.bindings[id.index]?.bind (fun x => x) | none
        let operator ← signature.primitive
        evalOperation library operator ((args.head?).map (·.type) |>.getD expression.type) expression.type
          (← args.mapM (evaluate fuel))
      | .qualify _ value | .checkSubtype _ value => evaluate fuel value
      | .convert target value =>
        let value ← evaluate fuel value
        if let .number n := value then
          if integral library target then
            return .number (Rat.ofInt (if n ≥ 0 then (n + 1/2).floor else (n - 1/2).ceil))
        return value
      | .aggregate items =>
        match (library.types[expression.type.index]?).map NominalType.shape with
          | some (.record _) => return .record (← items.mapM (fun item => evaluate fuel item.value))
          | some (.array _ _) =>
            if items.any (fun item => !item.choices.isEmpty) then none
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
