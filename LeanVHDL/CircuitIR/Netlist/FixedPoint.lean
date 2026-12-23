/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL.CircuitIR.Netlist.Bits

/-!
# Fixed-point equations for binary RTL

Declared indices determine bit weights. Alignment moves wires and extends
the high end according to the nominal signedness. The result ranges, rounding
style and overflow policy come from the same package as VHDL simulation.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering.FixedPoint

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- Convert a package sizing diagnostic to a source-located synthesis error. -/
private def checked (origin : Origin) (value : Except String α) : Result α :=
  match value with
  | .ok result => pure result
  | .error msg => fail msg origin

/-- Reject unsupported or unbounded operands before aligning any arrays. -/
private def format (d : Concurrent.Design) (owner : InstanceId) (arg : Expr) :
    Result Fixed.Format := do
  let [range] := (← Concurrent.inferExpressionSubtype d owner arg).indices
    | fail "missing fixed-point bounds" arg.origin
  let (some hi, some lo) := (rank? range.left, rank? range.right)
    | fail "invalid fixed-point bounds" arg.origin
  let f : Fixed.Format := ⟨hi,lo⟩
  checked arg.origin f.check
  if range.direction != .downto || f.width == 0 then
    fail "expected a nonempty descending fixed-point word" arg.origin
  return f

/-- Each destination position selects a source bit, sign extension or zero. -/
private def align (signed : Bool) (a b : Fixed.Format) (xs : List (Formula n)) :
    List (Formula n) :=
  let sign := if signed then xs.headD (.constant false) else .constant false
  let bits := xs.toArray
  (List.range b.width).map fun (i : Nat) =>
    let pos := a.hi - b.hi + (i : Int)
    if pos < 0 then sign else bits[pos.toNat]?.getD (.constant false)

/-- Detect high bits inconsistent with the retained sign or zero extension. -/
private def overflow (signed : Bool) (a b : Fixed.Format) (xs : List (Formula n)) :
    Formula n :=
  let sign := if signed then xs.headD (.constant false) else .constant false
  let high := if b.hi < a.lo then xs else
    (xs.drop (if signed then 1 else 0)).take (a.hi - b.hi).toNat
  high.foldl (fun test bit => .binary .or test
    (if b.hi < a.lo then bit else .binary .xor sign bit)) (.constant false)

/-- Round to nearest even. An increment at the positive limit saturates
when requested. Negative ties use the same low-bit test. -/
private def rounded (signed saturate : Bool) (lost kept : List (Formula n))
    (origin : Origin) : Result (List (Formula n)) := do
  let guardBit :: tail := lost | return kept
  let sticky := tail.foldl (Formula.binary .or) kept.getLast!
  let up := Formula.binary .and guardBit sticky
  let next ← binaryBits "+" true signed kept (integerBits 1 kept.length) origin
  let (_,high) := Fixed.limits signed kept.length
  let limit := equalBits kept (integerBits high kept.length)
  let inc := if saturate then Formula.binary .and up (.not limit) else up
  return chooseBits inc next kept

/-- Quantize a word after aligning the binary points. Test overflow before
rounding, as the package does when a high bit has already been lost. -/
private def resize (signed : Bool) (p : Fixed.Policy) (a b : Fixed.Format)
    (xs : List (Formula n)) (origin : Origin) : Result (List (Formula n)) := do
  checked origin b.check
  if b.width == 0 || xs.length != a.width then fail "unexpected fixed-point width" origin
  let mut result := align signed a b xs
  if p.round && b.lo > a.lo && b.lo ≤ a.hi + 1 then
    result ← rounded signed p.saturate (xs.drop (a.hi - b.lo + 1).toNat) result origin
  if p.saturate && a.hi > b.hi then
    let (low,high) := Fixed.limits signed b.width
    let sign := if signed then xs.head! else Formula.constant false
    let limit := chooseBits sign (integerBits low b.width) (integerBits high b.width)
    result := chooseBits (overflow signed a b xs) limit result
  return result

/-- Package size templates contribute bounds only. Other control arguments
must be static, including explicit rounding and overflow options. -/
private def setting (d : Concurrent.Design) (owner : InstanceId) (arg : Expr) : Result Fixed.Input := do
  if (Fixed.signed? d.program.behavior.library arg.type).isSome then
    return {type := arg.type, value := .array [], format := some (← format d owner arg)}
  if arg.staticness == .dynamic then fail "dynamic fixed-point setting" arg.origin
  return {type := arg.type, value := ← Concurrent.evaluate d owner arg}

/-- A logic-vector conversion relabels bits. Numeric conversions rescale
the coefficient, with explicit policy arguments overriding defaults. -/
private def convert (d : Concurrent.Design) (owner : InstanceId) (op : String)
    (signed : Bool) (policy : Fixed.Policy) (arg : Expr) (more : List Expr)
    (xs : List (Formula n)) : Result (List (Formula n)) := do
  let fixed := (Fixed.signed? d.program.behavior.library arg.type).isSome
  if more.isEmpty then return if fixed then .constant false :: xs else xs
  let settings ← more.mapM (setting d owner)
  let (dest, styles) ← if ["to_signed", "to_unsigned"].contains op then do
      let size :: rest := settings | fail "missing vector size" arg.origin
      let width ← checked arg.origin size.integer
      pure (Fixed.Format.mk (width - 1) 0, rest)
    else checked arg.origin (Fixed.destination settings)
  let p ← checked arg.origin (Fixed.options policy styles)
  if arg.type == Builtin.logicVector then
    unless xs.length == dest.width do fail "logic vector length does not match fixed range" arg.origin
    return xs
  let source ← if fixed then format d owner arg else pure (Fixed.Format.mk (xs.length - 1 : Int) 0)
  resize signed p source dest xs arg.origin

/-- Scale the dividend to include the package guard bits, then round the
truncated quotient to the specified result range. -/
private def divide (signed : Bool) (p : Fixed.Policy) (a b f : Fixed.Format)
    (xs ys : List (Formula n)) (origin : Origin) : Result (List (Formula n)) := do
  let work : Fixed.Format := ⟨f.hi, f.lo - p.guards⟩
  checked origin work.check
  let shift := (a.lo - b.lo - work.lo).toNat
  let scaled := xs ++ List.replicate shift (.constant false)
  let q ← binaryBits "/" true signed (resizeBits signed work.width scaled) ys origin
  resize signed {p with saturate := false} work f q origin

/-- Align operands before addition, comparison or remainder. A full
product already has the destination scale. -/
private def binary (op : String) (signed : Bool) (p : Fixed.Policy) (a b : Fixed.Format)
    (xs ys : List (Formula n)) (origin : Origin) : Result (List (Formula n)) := do
  let f := Fixed.resultFormat op signed a b
  checked origin f.check
  if op == "*" then return ← binaryBits op true signed xs ys origin
  if op == "/" then return ← divide signed p a b f xs ys origin
  let common : Fixed.Format := ⟨max f.hi (max a.hi b.hi), min a.lo b.lo⟩
  checked origin common.check
  let left := align signed a common xs
  let right := align signed b common ys
  let result ← binaryBits op true signed left right origin
  if ["rem", "mod"].contains op then return result.drop (result.length - f.width)
  return result

/-- Dispatch only calls resolved to a fixed-point package instance. -/
def operation (d : Concurrent.Design) (owner : InstanceId) (lower : Expr → Result (List (Formula n)))
    (e : Expr) (op : String) (generics args : List Expr) : Result (List (Formula n)) := do
  let arg :: more := args | fail "missing fixed-point operand" e.origin
  let sign := Fixed.signed? d.program.behavior.library
  let some signed := (sign e.type).orElse (fun _ => sign arg.type)
    | fail "expected a fixed-point operand" e.origin
  let p ← checked e.origin (Fixed.policy (← generics.mapM (Concurrent.evaluate d owner)))
  let xs ← lower arg
  if ["to_slv", "to_sulv"].contains op then return xs
  if ["to_sfixed", "to_ufixed", "resize", "to_signed", "to_unsigned"].contains op then
    return ← convert d owner op signed p arg more xs
  let a ← format d owner arg
  if more.isEmpty && ["abs","-"].contains op then
    return ← unaryBits op true (resizeBits signed (a.width + 1) xs) e.origin
  let [other] := more | fail s!"unsupported fixed-point primitive '{op}'" e.origin
  unless sign other.type == some signed do fail "expected matching fixed-point operands" other.origin
  let b ← format d owner other
  binary op signed p a b xs (← lower other) e.origin

end LeanVHDL.CircuitIR.Netlist.Lowering.FixedPoint
