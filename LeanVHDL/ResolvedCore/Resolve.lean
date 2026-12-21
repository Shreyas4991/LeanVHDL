/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Analyze

/-!
# Scalar expressions and object references

The scalar expression resolver interprets a syntax tree in the scope of an elaborated
instance. It looks up objects, selects operators using operand and result types, and checks
whether a signal is writable.

`staticValue?` evaluates the supported constant expressions, including quantities used in
signal delays.
-/

namespace LeanVHDL.ResolvedCore
open VHDLFrontEnd

structure Scope where
  source : Nat
  owner : InstanceId
  visibility : Visibility
  objects : List ObjectId := []
  deriving Repr, Inhabited

def lookupObject? (design : Design) (scope : Scope) (key : String) : Option ObjectId :=
  scope.objects.find? fun id => (design.objects[id.index]?).any (fun object => object.name.key == key)

def isSignal (object : ObjectDecl) : Bool :=
  match object.kind with | .signal | .port _ => true | _ => false

def writableSignal (object : ObjectDecl) : Bool :=
  match object.kind with | .signal | .port .out | .port .inout | .port .buffer => true | _ => false

/-- Evaluate locally static scalar expressions, with a bounded recursive walk.
A missing result also covers non-static expressions and undefined arithmetic. -/
def staticValue? (design : Design) (expression : Expr) : Option Value :=
  let rec evaluate : Nat → Expr → Option Value
    | 0, _ => none
    | fuel+1, expr => do
      match expr.term with
      | .literal value => return value
      | .read id =>
        let object ← design.objects[id.index]?
        if object.kind != .constant then none else object.initial
      | .call id args =>
        let subprogram ← design.subprograms[id.index]?
        evalBuiltin subprogram.builtin (← args.mapM (evaluate fuel))
      | _ => none
  evaluate 1024 expression

private def digits (base : Nat) (text : String) : Option Int := do
  if text.isEmpty then none else pure ()
  let mut value : Int := 0
  let mut previousDigit := false
  for ch in text.toLower.toList do
    if ch == '_' then
      if !previousDigit then none else pure ()
      previousDigit := false
    else
      let n := if ch.isDigit then ch.toNat - '0'.toNat else ch.toNat - 'a'.toNat + 10
      if !(ch.isDigit || ('a' ≤ ch && ch ≤ 'f')) || n ≥ base then none else pure ()
      value := value * base + n
      previousDigit := true
  if !previousDigit then none else return value

/-- Exact rational reading of an abstract literal; no host floating-point arithmetic. -/
def numericRatio? (text : String) : Option (Int × Int) := do
  let (base, mantissa, exponentText) ← match text.splitOn "#" with
    | [decimal] =>
      match decimal.toLower.splitOn "e" with
      | [mantissa] => some (10, mantissa, "0")
      | [mantissa, exponent] => some (10, mantissa, exponent)
      | _ => none
    | [base, mantissa, suffix] => do
      let base ← base.toNat?
      if base < 2 || base > 16 then none else pure ()
      let exponent := if suffix.isEmpty then "0" else String.ofList (suffix.toList.drop 1)
      if !suffix.isEmpty && !(suffix.startsWith "e" || suffix.startsWith "E") then none else pure ()
      some (base, mantissa, exponent)
    | _ => none
  let (negative, magnitude) := match exponentText.toList with
    | '+' :: rest => (false, String.ofList rest)
    | '-' :: rest => (true, String.ofList rest)
    | _ => (false, exponentText)
  let power ← digits 10 magnitude
  let exponent := if negative then -power else power
  if exponent.natAbs > 1000 then none else pure ()
  let (whole, fraction) ← match mantissa.splitOn "." with
    | [whole] => some (whole, "")
    | [whole, fraction] => if fraction.isEmpty then none else some (whole, fraction)
    | _ => none
  let whole ← digits base whole
  let fractionValue ← if fraction.isEmpty then some 0 else digits base fraction
  let denominator : Int := base ^ (fraction.replace "_" "").length
  let numerator := whole * denominator + fractionValue
  if exponent ≥ 0 then return (numerator * (base : Int)^exponent.toNat, denominator)
  else return (numerator, denominator * (base : Int)^exponent.natAbs)

private def checked (scope : Scope) (tree : CST.Tree) (expected : Option TypeId)
    (expression : Expr) : Result Expr := do
  if expected.any (· != expression.type) then
    return ← errorAt (View.origin scope.source tree) .typeMismatch "expression has an incompatible type"
  return { expression with origin := View.origin scope.source tree }

private def visibleSubprogram (scope : Scope) (name : String) (subprogram : Subprogram) : Bool :=
  let quoted := "\"" ++ subprogram.name ++ "\""
  if name == subprogram.name || name == quoted then
    scope.visibility.visible subprogram.packageName subprogram.name
  else (name == subprogram.packageName ++ "." ++ subprogram.name ||
    name == subprogram.packageName ++ "." ++ quoted) &&
      scope.visibility.libraries.contains ((subprogram.packageName.splitOn ".").head!)

mutual

/-- Resolve an expression using contextual types to select literals and overloads. -/
partial def resolveExpr (design : Design) (scope : Scope) (tree : CST.Tree)
    (expected : Option TypeId := none) : Result Expr := do
  let origin := View.origin scope.source tree
  let result ← match tree.kind? with
    | some .expression | some .association | some .parenthesizedExpr =>
      let [child] := View.nodes tree
        | errorAt origin .unsupported "expected one expression; aggregates and named function actuals are not implemented"
      if View.hasToken "=>" tree then
        errorAt origin .unsupported "aggregate associations are not implemented"
      else resolveExpr design scope child expected
    | some .literal =>
      match tree.tokens with
      | [token] =>
        if token.kind == .numeric then
          if token.text.contains '.' then
            return ← errorAt origin .unsupported "real literals are not implemented outside physical TIME literals"
          if (token.text.toLower.splitOn "e").any (fun part => part.startsWith "-") then
            return ← errorAt origin .invalidLiteral "integer literals cannot have a negative exponent"
          let some (numerator, denominator) := numericRatio? token.text
            | errorAt origin .invalidLiteral s!"invalid numeric literal '{token.text}'"
          if numerator % denominator != 0 then
            errorAt origin .unsupported "real-valued expressions are not implemented"
          else pure { type := Standard.integer, term := .literal (.integer (numerator / denominator)), origin }
        else if token.kind == .character then
          let character := token.text.toList[1]!
          if expected == some Standard.bit then
            if character == '0' || character == '1' then
              pure { type := Standard.bit, term := .literal (.bit (character == '1')), origin }
            else errorAt origin .invalidLiteral "expected a bit literal"
          else if expected == some Standard.logic then
            match Logic.ofChar? character with
            | some value => pure { type := Standard.logic, term := .literal (.logic value), origin }
            | none => errorAt origin .invalidLiteral "invalid std_ulogic enumeration literal"
          else errorAt origin .ambiguous "character literal needs an expected enumeration type"
        else errorAt origin .unsupported "string, bit-string, and access literals are not implemented"
      | _ => errorAt origin .invalidLiteral "malformed literal node"
    | some .physicalLiteral =>
      match tree.tokens with
      | [number, unit] =>
        let some (numerator, denominator) := numericRatio? number.text
          | errorAt origin .invalidLiteral "invalid physical literal"
        let some factor := Standard.timeUnit? unit.canonical
          | errorAt origin .unresolvedName s!"unknown time unit '{unit.text}'"
        let femtoseconds := numerator * factor
        if femtoseconds % denominator != 0 then
          errorAt origin .invalidLiteral "time literal is finer than the supported femtosecond resolution"
        else pure { type := Standard.time, term := .literal (.time (femtoseconds / denominator)), origin }
      | _ => errorAt origin .invalidLiteral "malformed physical literal"
    | some .binaryExpr | some .unaryExpr =>
      let operators := View.directTokens tree
      let [operator] := operators
        | errorAt origin .unsupported "expected one operator"
      resolveCall design scope tree operator.canonical (View.nodes tree) expected
    | some .name =>
      match View.nodes tree with
      | [child] => resolveExpr design scope child expected
      | [] => resolveSimpleName design scope tree expected
      | _ => errorAt origin .unsupported "unsupported name form"
    | some .selectedName => resolveSimpleName design scope tree expected
    | some .appliedName =>
      let some associations := View.child? .associationList tree
        | errorAt origin .unsupported "expected function actuals"
      let actuals := View.children .association associations
      let head := tree.children.filter (fun child => child.kind? != some .associationList)
      let name := View.text (.node .name head)
      if (lookupObject? design scope name).isSome then
        errorAt origin .unsupported "indexed objects are not implemented in the scalar core"
      else resolveCall design scope tree name actuals expected
    | some .attributeName =>
      let tokens := tree.tokens
      match tokens with
      | [objectName, apostrophe, attributeName] =>
        if apostrophe.text != "'" then errorAt origin .unsupported "invalid attribute name"
        else
          let some id := lookupObject? design scope (Identifier.ofToken objectName).key
            | errorAt origin .unresolvedName s!"unknown object '{objectName.text}'"
          let some object := design.objects[id.index]?
            | errorAt origin .invalidCore "invalid object reference"
          if !isSignal object then errorAt origin .typeMismatch "signal attribute requires a signal"
          else
            let type := (design.subtypes[object.subtype.index]!).base
            if attributeName.canonical == "event" then
              pure { type := Standard.boolean, term := .attribute id .event, origin }
            else if attributeName.canonical == "last_value" then
              pure { type, term := .attribute id .lastValue, origin }
            else errorAt origin .unsupported s!"unsupported signal attribute '{attributeName.text}'"
      | _ => errorAt origin .unsupported "unsupported attribute syntax"
    | _ => errorAt origin .unsupported s!"unsupported expression node {repr tree.kind?}"
  checked scope tree expected result

private partial def resolveSimpleName (design : Design) (scope : Scope) (tree : CST.Tree)
    (_expected : Option TypeId) : Result Expr := do
  let origin := View.origin scope.source tree
  let key := View.text tree
  if let some id := lookupObject? design scope key then
    let some object := design.objects[id.index]?
      | errorAt origin .invalidCore "invalid object reference"
    let some subtype := design.subtypes[object.subtype.index]?
      | errorAt origin .invalidCore "invalid subtype reference"
    return { type := subtype.base, term := .read id, origin }
  else if key == "true" || key == "false" then
    return { type := Standard.boolean, term := .literal (.boolean (key == "true")), origin }
  else
    let unsupported := scope.visibility.imports.filter (fun item =>
      (design.packages.find? (fun pkg => pkg.name == item.packageName)).any (! ·.implemented))
    let suffix := if unsupported.isEmpty then "" else
      " (some imported packages, including numeric_std, have no implemented exports yet)"
    errorAt origin .unresolvedName s!"unknown or invisible object '{key}'{suffix}"

private partial def resolveCall (design : Design) (scope : Scope) (tree : CST.Tree)
    (name : String) (arguments : List CST.Tree) (expected : Option TypeId) : Result Expr := do
  let origin := View.origin scope.source tree
  let candidates := design.subprograms.toList.zipIdx |>.filter fun (subprogram, _) =>
    visibleSubprogram scope name subprogram && subprogram.parameters.length == arguments.length &&
      !(expected.any (· != subprogram.result))
  if candidates.isEmpty then
    return ← errorAt origin .unresolvedName s!"no visible overload of '{name}' with the required signature"
  let mut successes : List Expr := []
  let mut failures : Diagnostics := []
  for (subprogram, index) in candidates do
    let attempt : Result Expr := do
      let mut values := []
      for (argument, parameter) in arguments.zip subprogram.parameters do
        let value ← resolveExpr design scope argument (some parameter.type)
        if parameter.class_ == .signal then
          match value.term with
          | .read id =>
            if !(design.objects[id.index]?).any isSignal then
              errorAt value.origin .typeMismatch "edge detection requires a signal argument"
          | _ => errorAt value.origin .typeMismatch "edge detection requires a signal argument"
        values := values ++ [value]
      return { type := subprogram.result, term := .call ⟨index⟩ values, origin }
    match attempt with
    | .ok value => successes := successes ++ [value]
    | .error errors => failures := failures ++ errors
  match successes with
  | [value] => return value
  | [] =>
    if let some error := failures.find? (fun e => e.code == .unresolvedName || e.code == .unsupported) then
      throw [error]
    else errorAt origin .typeMismatch s!"no type-compatible overload of '{name}'"
  | _ => errorAt origin .ambiguous s!"ambiguous overload of '{name}'"

end

end LeanVHDL.ResolvedCore
