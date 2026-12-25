/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.FixedPoint
import LeanVHDL.CircuitIR.Netlist.Address

/-!
# Lowering typed VHDL expressions to scalar equations

Signal reads use the elaborated instance and its port aliases. Each vector
preserves the left-to-right order of the selected leaves, including slices
and record fields. Static values use the same evaluator as elaboration.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- Flatten a static aggregate according to its declared element types. -/
private def literal (encoding : StateEncoding) (lib : Library) (origin : Origin) :
    Nat → TypeId → Value → Result (List (Formula n))
  | 0, _, _ => fail "literal nesting exceeds the design limit" origin
  | fuel+1, type, value => do
    match value, lib.types[type.index]!.shape with
    | .array xs, .array _ sid =>
      xs.flatMapM (literal encoding lib origin fuel lib.subtypes[sid.index]!.base)
    | .record xs, .record fields =>
      if xs.length != fields.length then fail "incomplete record literal" origin
      (xs.zip fields).flatMapM fun (v,_,sid) => literal encoding lib origin fuel lib.subtypes[sid.index]!.base v
    | _, _ => return (← encodeValue lib encoding type value origin).map Formula.constant

/-- Arithmetic wraps at the vector width. A comparison must preserve the
entire integer, even if it lies outside the vector's range. -/
private def scalarOperand (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (op : String) (signed : Bool)
    (e : Expr) (width : Nat) : Result (List (Formula n)) := do
  let full := ["=", "/=", "<", ">", "<=", ">=", "/", "mod", "rem"].contains op
  if e.staticness == .dynamic then
    let (negative, bits) ← integerSource ctx lower e
    if negative && !signed then fail "signed operand may be negative" e.origin
    let size := bits.length + if signed && !negative then 1 else 0
    let target := if full then max width size else width
    return if target < bits.length then bits.drop (bits.length - target)
      else resizeBits negative target bits
  let value ← integer ctx e
  if !signed && value < 0 then fail "expected a natural operand" e.origin
  let magnitude := if value < 0 then -(value + 1) else value
  let needed := if magnitude == 0 then 1 else magnitude.toNat.log2 + (if signed then 2 else 1)
  let size := if full then max width needed else width
  return integerBits value size

/-- Normalize scalar constants before extending the vector operands. -/
private def pair (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (op : String) (signed : Bool) (a b : Expr) : Result (List (Formula n) × List (Formula n)) := do
  if a.type == Builtin.integer || a.type == Builtin.universalInteger then
    let ys ← lower b
    return (← scalarOperand ctx lower op signed a ys.length, ys)
  if b.type == Builtin.integer || b.type == Builtin.universalInteger then
    let xs ← lower a
    return (xs, ← scalarOperand ctx lower op signed b xs.length)
  return (← lower a, ← lower b)

/-- The size overload can take a template vector. Its data is irrelevant. -/
private def vectorSize (ctx : Context n) (arg : Expr) : Result Nat := do
  if Builtin.packedVector arg.type then
    let s ← Concurrent.inferExpressionSubtype ctx.checked.design ctx.owner arg
    let [r] := s.indices | fail "missing vector size" arg.origin
    let some width := r.length | fail "invalid vector bounds" arg.origin
    return width
  let width ← integer ctx arg
  if width < 0 || width.toNat > ctx.checked.design.limits.maxLeaves then
    fail "invalid resize width" arg.origin
  return width.toNat

/-- Normalize mixed vector/scalar overloads and user-defined enumeration
comparisons using the resolved argument types. -/
private def dyadic (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (e : Expr) (op : String) (numeric signed : Bool) (a b : Expr) : Result (List (Formula n)) := do
  let (xs,ys) ← pair ctx lower op signed a b
  let scalar := fun (t : TypeId) => t == Builtin.integer || t == Builtin.universalInteger
  if numeric && ["/","rem","mod"].contains op && (scalar a.type || scalar b.type) then
    return ← mixedDivision op signed (scalar a.type) xs ys e.origin
  if op == "&" && xs.length + ys.length > ctx.checked.design.limits.maxLeaves then
    fail "concatenation exceeds the design limit" e.origin
  if ["and","or","xor","xnor","nand","nor"].contains op then
    if scalarType a.type && !scalarType b.type then
      return ← binaryBits op numeric signed (List.replicate ys.length (← single xs a.origin)) ys e.origin
    if scalarType b.type && !scalarType a.type then
      return ← binaryBits op numeric signed xs (List.replicate xs.length (← single ys b.origin)) e.origin
  if numeric && ["+", "-"].contains op then
    if scalarType a.type then return ← binaryBits op true signed (resizeBits false ys.length xs) ys e.origin
    if scalarType b.type then return ← binaryBits op true signed xs (resizeBits false xs.length ys) e.origin
  let enum := (states ctx.checked.design.program.behavior.library a.type).isSome
  if enum && ctx.encoding == .oneHot && ["=","/="].contains op then
    let same := stateEqual true xs ys
    return [if op == "=" then same else .not same]
  if enum && ctx.encoding == .oneHot && ["<",">","<=",">="].contains op then
    return ← binaryBits op true false xs.reverse ys.reverse e.origin
  if op == "std_match" then return [equalBits xs ys]
  binaryBits op (numeric || enum) signed xs ys e.origin

/-- Integer expressions are signed, including address calculations and
bounded process counters. Truncate only the unused upper half of a product. -/
private def integerOperation (lower : Expr → Result (List (Formula n)))
    (e : Expr) (op : String) (args : List Expr) : Result (List (Formula n)) := do
  match args with
  | [arg] =>
    let bits ← lower arg
    if op == "to_integer" then
      let signed := signedType arg.type
      if bits.isEmpty || bits.length > (if signed then 32 else 31) then
        fail "conversion may exceed the INTEGER range" e.origin
      return resizeBits signed 32 bits
    if op == "+" then return bits
    unaryBits op true bits e.origin
  | [a,b] =>
    let bits ← binaryBits op true true (← lower a) (← lower b) e.origin
    return bits.drop (bits.length - 32)
  | _ => fail "expected unary or binary integer operation" e.origin

/-- Dispatch by resolved operator. Never infer signedness from a VHDL identifier. -/
private def operation (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (e : Expr) (callee : Callee) (args : List Expr) : Result (List (Formula n)) := do
  let raw ← ctx.op callee
  if let .declaration id := callee then
    let d := ctx.checked.design
    if let some (.fixed, generics) := Concurrent.arithmeticSettings d.program.behavior.library id then
      return ← FixedPoint.operation ctx lower e raw generics args
  let op := (raw.dropPrefix "?").toString
  let op := if raw == "??" then raw else op
  if op == "to_integer" || (!args.isEmpty && args.all (fun a => integerType a.type) &&
      (integerType e.type || e.type == Builtin.boolean)) then
    return ← integerOperation lower e op args
  if let arg :: _ := args then
    if ["to_x01","to_x01z","to_ux01","to_01"].contains op then return ← lower arg
    if op == "is_x" then return [.constant false]
  let numeric := args.any (fun a => Builtin.numericVector a.type)
  let signed := args.any (fun a => signedType a.type)
  match args with
  | [a] => unaryBits op numeric (← lower a) e.origin
  | [a,b] =>
    if ["resize", "to_unsigned", "to_signed"].contains op then
      let width ← vectorSize ctx b
      if op != "resize" then
        return ← scalarOperand ctx lower op (op == "to_signed") a width
      return resizeBits signed width (← lower a)
    if ["shift_left","shift_right","rotate_left","rotate_right","sll","srl","sla","sra","rol","ror"].contains op then
      if b.staticness == .dynamic then
        let (negative, count) ← integerSource ctx lower b
        return ← dynamicShift op numeric signed negative (← lower a) count e.origin
      return ← shiftBits op numeric signed (← lower a) (← integer ctx b) e.origin
    dyadic ctx lower e op numeric signed a b
  | _ => fail s!"unsupported primitive '{op}'" e.origin

/-- Follow the aggregate order computed by the semantic pass for named,
positional and OTHERS choices. Record fields are already in declaration order. -/
private def aggregate (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (e : Expr) (items : List AggregateItem) : Result (List (Formula n)) := do
  let design := ctx.checked.design
  let lib := design.program.behavior.library
  if let .record _ := lib.types[e.type.index]!.shape then
    return ← items.flatMapM (fun item => lower item.value)
  let subtype ← Concurrent.inferExpressionSubtype design ctx.owner e
  let order ← Concurrent.aggregateOrder lib e.type items subtype.indices design.limits.maxLeaves e.origin
  let entries := items.toArray
  order.toList.flatMapM fun i => lower entries[i]!.value

/-- Check each constrained view before removing its wrapper from the circuit. -/
private def checkedView (ctx : Context n) (sid : SubtypeId) (bits : List (Formula n))
    (origin : Origin) : Result (List (Formula n)) := do
  let design := ctx.checked.design
  let subtype ← Concurrent.specialize design ctx.owner sid
  if scalarType subtype.type.template then
    unless fullBooleanDomain design.program.behavior.library subtype do
      fail "subtype check excludes a Boolean value" origin
  else if !subtype.indices.isEmpty && encodedSize design.program.behavior.library ctx.encoding 1024 subtype != bits.length then
    fail "array subtype length mismatch" origin
  return bits

/-- Read a fully selected name. A constant array contributes literal ROM
data. A variable reads the current activation and signals read the previous
settled value, regardless of earlier assignments to the same signal. -/
private def selectedBits (ctx : Context n) (locals : Locals n) (e : Expr) :
    Result (List (Formula n)) := do
  let d := ctx.checked.design
  let lib := d.program.behavior.library
  if let some id := denotedObject e then
    if let some slots := locals.lookup id then
      let r ← localRegion ctx.encoding d ctx.owner ctx.shapes d.limits.maxDepth e
      unless slots.length == r.width do fail "local width mismatch" e.origin
      return ← requireBits ((slots.drop r.start).take r.size) e.origin
    if let some (.object obj) := lib.bindings[id.index]?.join then
      if [.constant,.generic_].contains obj.class_ then
        let v ← Concurrent.evaluate d ctx.owner e
        return ← literal ctx.encoding lib e.origin d.limits.maxDepth e.type v
  let row ← Concurrent.selectSignal d ctx.owner e
  return (← ctx.wires row.leaves).map fun (pin,info) => .read pin info

/-- Retain ROM data in a single word layout. The decoder supplies one
condition per row except the final, exhaustive fallback. -/
private def rom (rows : List (Option (Formula n) × List (Formula n))) :
    Option (List (Formula n)) := do
  guard (rows.length > 1)
  let data ← rows.mapM fun (_,bits) => bits.mapM fun
    | .constant x => some x
    | _ => none
  let tests := (← rows.dropLast.mapM (·.1)).toArray
  let spec : WordSpec := {op := .lookup data, signed := false,
                          left := List.replicate tests.size none, right := []}
  return (List.range spec.width).reverse.map fun i => .word spec i tests.size (fun j => tests[j])

/-- Each address selects exactly one row. The last row is a total fallback. -/
private def readSelected (ctx : Context n) (locals : Locals n)
    (lower : Expr → Result (List (Formula n))) (e : Expr) : Result (List (Formula n)) := do
  let depth := ctx.checked.design.limits.maxDepth
  if staticName depth e then return ← selectedBits ctx locals e
  let decoded ← (← selections ctx lower depth e).mapM fun (test,name) => do
    pure (test, ← selectedBits ctx locals name)
  if let some word := rom decoded then return word
  let (_,last) :: rows := decoded.reverse
    | fail "empty memory" e.origin
  let mut result := last
  for (test,row) in rows do
    let some enable := test | fail "ambiguous memory selection" e.origin
    result := chooseBits enable row result
  return result

/-- Lower a typed expression within a bounded recursive descent. -/
private def expression (ctx : Context n) (locals : Locals n) :
    Nat → Expr → Result (List (Formula n))
  | 0, e => fail "expression depth exceeded" e.origin
  | fuel+1, e => do
    let design := ctx.checked.design
    let lower := expression ctx locals fuel
    match e.term with
    | .checkSubtype sid v | .qualify sid v | .arrayView sid v =>
      return ← checkedView ctx sid (← lower v) e.origin
    | .reference id =>
      if let some value := locals.lookup id then return ← requireBits value e.origin
    | .index base _ | .slice base _ | .field base _ =>
      if e.staticness == .dynamic || (denotedObject base).any (fun id => (locals.lookup id).isSome) then
        return ← readSelected ctx locals lower e
    | _ => pure ()
    if e.staticness != .dynamic then
      let value ← Concurrent.evaluate design ctx.owner e
      return ← literal ctx.encoding design.program.behavior.library e.origin (fuel+1) e.type value
    match e.term with
    | .call callee args => do
      if let .declaration id := callee then
        if let some (.callable sig) := design.program.behavior.library.bindings[id.index]?.join then
          if sig.primitive.isNone && sig.pure_ then
            if let some call := ctx.invoke then return ← call id args (← args.mapM lower) e.origin
      operation ctx lower e callee args
    | .aggregate items => aggregate ctx lower e items
    | .convert target v =>
      if target == v.type && scalarType target then lower v
      else if integerType target && integerType v.type then lower v
      else if Builtin.packedVector target && Builtin.packedVector v.type then lower v
      else fail "unsupported dynamic type conversion" e.origin
    | .reference _ | .field .. | .index .. | .slice .. =>
      readSelected ctx locals lower e
    | _ => fail "unsupported expression form" e.origin

/-- Bound the expanded tree before equality, dependency collection and
printing traverse shared subexpressions once for each occurrence. -/
private def spend : Nat → Nat → Formula n → Option Nat
  | 0, _, _ | _, 0, _ => none
  | _+1, k+1, .constant _ | _+1, k+1, .read .. => some k
  | d+1, k+1, .word _ _ m args =>
    (List.finRange m).foldlM (fun left i => spend d left (args i)) k
  | d+1, k+1, .not a => spend d k a
  | d+1, k+1, .binary _ a b => do spend d (← spend d k a) b
  | d+1, k+1, .choose c a b => do spend d (← spend d (← spend d k c) a) b

/-- Reject excessive expansion of a single bus or scalar equation. -/
def checkSize (bits : List (Formula n)) (origin : Origin) : Result Unit := do
  let mut remaining := 1000000
  for bit in bits do
    let some k := spend 1024 remaining bit | fail "equation expansion exceeds synthesis limits" origin
    remaining := k

/-- Compile all scalar leaves of a value. -/
def Context.bits (ctx : Context n) (e : Expr) (locals : Locals n := []) :
    Result (List (Formula n)) := do
  let design := ctx.checked.design
  let bits ← expression ctx locals design.limits.maxDepth (instantiate design ctx.params e)
  checkSize bits e.origin
  return bits

/-- A branch condition or control signal must denote one bit. -/
def Context.bit (ctx : Context n) (e : Expr) (locals : Locals n := []) : Result (Formula n) := do
  single (← ctx.bits e locals) e.origin

end LeanVHDL.CircuitIR.Netlist.Lowering
