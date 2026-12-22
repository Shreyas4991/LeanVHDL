/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Bits
import LeanVHDL.CircuitIR.Netlist.Unroll

/-!
# Lowering typed VHDL expressions to scalar equations

Signal reads use the elaborated instance and its port aliases. Each vector
preserves the left-to-right order of the selected leaves, including slices
and record fields. Static values use the same evaluator as elaboration.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- Inputs to expression lowering within a single elaborated instance. -/
structure Context (n : Nat) where
  /-- Shared hierarchy, type information and generic values. -/
  checked : Concurrent.CheckedDesign
  /-- Source-to-wire mapping for the complete design. -/
  nets : Array Net
  /-- The index of a wire is bounded by the size of the catalogue. -/
  size : nets.size = n
  /-- Instance whose declarations are visible to the expression. -/
  owner : InstanceId
  /-- Discrete values bound by the enclosing FOR loops. -/
  params : Parameters := []
  /-- Product bound for the remaining nested iterations. -/
  budget : Nat := checked.design.limits.evaluationFuel

/-- Resolve an elaborated scalar signal to its net identity. -/
def Context.pin (ctx : Context n) (leaf : Concurrent.SignalLeaf) : Result (Fin n) := do
  return (← netOf ctx.nets leaf).cast ctx.size

/-- Select leaves using the caller's scope and static index rules. -/
def Context.select (ctx : Context n) (e : Expr) : Result (List (Fin n)) := do
  let selected ← Concurrent.selectSignal ctx.checked.design ctx.owner e
  selected.leaves.mapM ctx.pin

/-- Read the primitive associated with the resolved overload. -/
def Context.op (ctx : Context n) (callee : Callee) : Result String :=
  operator ctx.checked.design.program.behavior.library callee

/-- Flatten a static aggregate according to its declared element types. -/
private def literal (lib : Library) (origin : Origin) :
    Nat → TypeId → Value → Result (List (Formula n))
  | 0, _, _ => fail "literal nesting exceeds the design limit" origin
  | fuel+1, type, value => do
    match value, lib.types[type.index]!.shape with
    | .array xs, .array _ sid =>
      xs.flatMapM (literal lib origin fuel lib.subtypes[sid.index]!.base)
    | .record xs, .record fields =>
      if xs.length != fields.length then fail "incomplete record literal" origin
      (xs.zip fields).flatMapM fun (v,_,sid) => literal lib origin fuel lib.subtypes[sid.index]!.base v
    | _, _ => return [.constant (← bitValue type value origin)]

/-- A static shift or scalar arithmetic operand must be independent of signal values. -/
private def integer (ctx : Context n) (e : Expr) : Result Int := do
  if e.staticness == .dynamic then fail "dynamic integer operand" e.origin
  let .number v ← Concurrent.evaluate ctx.checked.design ctx.owner e
    | fail "expected an integer" e.origin
  if v.den != 1 then fail "non-integral operand" e.origin
  return v.num

/-- Conversion between signed and unsigned views preserves the bit positions. -/
private def signedType (t : TypeId) : Bool := t == Builtin.signed || t == Builtin.bitSigned

/-- Arithmetic wraps at the vector width. A comparison must preserve the
entire integer, even if it lies outside the vector's range. -/
private def scalarOperand (ctx : Context n) (op : String) (signed : Bool)
    (e : Expr) (width : Nat) : Result (List (Formula n)) := do
  let value ← integer ctx e
  if !signed && value < 0 then fail "expected a natural operand" e.origin
  if ["/", "mod", "rem"].contains op then
    let limit : Int := 2 ^ (if signed then width - 1 else width)
    if value < -limit || value >= limit then
      fail "division scalar exceeds vector width, use an explicitly sized vector" e.origin
  let compare := ["=", "/=", "<", ">", "<=", ">="].contains op
  let size := if compare then max width (value.natAbs.log2 + 2) else width
  return integerBits value size

/-- Normalize scalar constants before extending the vector operands. -/
private def pair (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (op : String) (signed : Bool) (a b : Expr) : Result (List (Formula n) × List (Formula n)) := do
  if a.type == Builtin.integer || a.type == Builtin.universalInteger then
    let ys ← lower b
    return (← scalarOperand ctx op signed a ys.length, ys)
  if b.type == Builtin.integer || b.type == Builtin.universalInteger then
    let xs ← lower a
    return (xs, ← scalarOperand ctx op signed b xs.length)
  return (← lower a, ← lower b)

/-- Dispatch by resolved operator. Never infer signedness from a VHDL identifier. -/
private def operation (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (e : Expr) (callee : Callee) (args : List Expr) : Result (List (Formula n)) := do
  let op ← ctx.op callee
  let numeric := args.any (fun a => Builtin.numericVector a.type)
  let signed := args.any (fun a => signedType a.type)
  match args with
  | [a] => unaryBits op numeric (← lower a) e.origin
  | [a,b] =>
    if op == "resize" then
      let width ← integer ctx b
      if width < 0 || width.toNat > ctx.checked.design.limits.maxLeaves then
        fail "invalid resize width" b.origin
      return resizeBits signed width.toNat (← lower a)
    if ["shift_left","shift_right","rotate_left","rotate_right","sll","srl","sla","sra","rol","ror"].contains op then
      return ← shiftBits op numeric signed (← lower a) (← integer ctx b) e.origin
    let (xs,ys) ← pair ctx lower op signed a b
    if op == "&" && xs.length + ys.length > ctx.checked.design.limits.maxLeaves then
      fail "concatenation exceeds the design limit" e.origin
    if ["and","or","xor","xnor","nand","nor"].contains op then
      if scalarType a.type && !scalarType b.type then
        return ← binaryBits op numeric signed (List.replicate ys.length (← single xs a.origin)) ys e.origin
      if scalarType b.type && !scalarType a.type then
        return ← binaryBits op numeric signed xs (List.replicate xs.length (← single ys b.origin)) e.origin
    binaryBits op numeric signed xs ys e.origin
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
  else if !subtype.indices.isEmpty && Concurrent.leafCount 1024 subtype != bits.length then
    fail "array subtype length mismatch" origin
  return bits

/-- Temporaries assigned earlier in the current activation. Signal reads
always refer to the current net, never a pending assignment. -/
abbrev Locals (n : Nat) := List (DeclId × List (Formula n))

/-- Select an index or slice of a temporary using its declared bounds,
including nonzero low bounds and ascending arrays. -/
private def localPart (ctx : Context n) (base e : Expr) (bits : List (Formula n)) :
    Result (List (Formula n)) := do
  let design := ctx.checked.design
  let [range] := (← Concurrent.inferExpressionSubtype design ctx.owner base).indices
    | fail "expected a one-dimensional temporary" base.origin
  unless range.length == some bits.length do fail "expected scalar elements" base.origin
  let (start, count) ← match e.term with
    | .index _ [i] => do
      if i.staticness == .dynamic then fail "dynamic temporary index" i.origin
      pure (← Concurrent.evaluate design ctx.owner i, 1)
    | .slice _ r => do
      if r.left.staticness == .dynamic || r.right.staticness == .dynamic then
        fail "dynamic temporary slice" e.origin
      let part ← Concurrent.evaluateBounds design ctx.owner r
      unless range.direction == part.direction do fail "slice direction mismatch" e.origin
      let some count := part.length | fail "invalid slice bounds" e.origin
      pure (part.left, count)
    | _ => fail "expected one index or slice" e.origin
  if count == 0 then return []
  let some first := rank? range.left | fail "invalid vector bounds" base.origin
  let some pos := rank? start | fail "invalid vector index" e.origin
  let offset := if range.direction == .to then pos - first else first - pos
  if offset < 0 || offset.toNat + count > bits.length then fail "selection out of bounds" e.origin
  return (bits.drop offset.toNat).take count

/-- Decode a dynamic unsigned index into one enable per word. Require the
address space to match the declared index domain exactly. A missing address
would otherwise turn an indexing error into a read of an unrelated word. -/
def decodeRows (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (base index : Expr) : Result (List (Formula n × List Concurrent.SignalLeaf)) := do
  let (term, constraint) := match index.term with
    | .checkSubtype sid v => (v.term, some sid)
    | other => (other, none)
  let .call f [addr] := term | fail "expected to_integer(unsigned address)" index.origin
  unless (← ctx.op f) == "to_integer" && [Builtin.unsigned, Builtin.bitUnsigned].contains addr.type do
    fail "expected to_integer(unsigned address)" index.origin
  let rows ← Concurrent.selectSignal ctx.checked.design ctx.owner base
  let [range] := rows.subtype.indices | fail "expected a single array dimension" base.origin
  let some length := range.length | fail "invalid memory bounds" base.origin
  let bits ← lower addr
  let low := if range.direction == .to then range.left else range.right
  unless rank? low == some 0 && !bits.isEmpty && length == 2 ^ bits.length do
    fail "address must cover exactly the array indices from zero" index.origin
  if let some sid := constraint then
    let design := ctx.checked.design
    let subtype ← Concurrent.specialize design ctx.owner sid
    let accepts := Concurrent.valueInSubtype design.program.behavior.library design.limits.maxDepth subtype
    unless accepts range.left && accepts range.right do fail "index subtype excludes a row" index.origin
  (List.range length).mapM fun i => do
    let pos := if range.direction == .to then i else length - 1 - i
    let enable := equalBits bits (integerBits i bits.length)
    return (enable, (← rows.region pos).leaves)

/-- Convert selected leaves to reads of the pre-activation signal state. -/
private def reads (ctx : Context n) (leaves : List Concurrent.SignalLeaf) :
    Result (List (Formula n)) :=
  leaves.mapM fun leaf => do
    return .read (← ctx.pin leaf) (← view ctx.checked leaf).info

/-- The final address is the fallback because the decoder covers every code. -/
private def readWord (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (base index : Expr) : Result (List (Formula n)) := do
  let (_, last) :: rows := (← decodeRows ctx lower base index).reverse
    | fail "empty memory" base.origin
  let mut result ← reads ctx last
  for (enable, leaves) in rows do
    result := (← reads ctx leaves).zipWith (Formula.choose enable) result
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
      if let some value := locals.lookup id then return value
    | .index base _ | .slice base _ =>
      if let .reference id := base.term then
        if let some value := locals.lookup id then return ← localPart ctx base e value
      if let .index _ [i] := e.term then
        if i.staticness == .dynamic then return ← readWord ctx lower base i
    | _ => pure ()
    if e.staticness != .dynamic then
      let value ← Concurrent.evaluate design ctx.owner e
      return ← literal design.program.behavior.library e.origin (fuel+1) e.type value
    match e.term with
    | .call callee args => operation ctx lower e callee args
    | .aggregate items => aggregate ctx lower e items
    | .convert target v =>
      if Builtin.packedVector target && Builtin.packedVector v.type then lower v
      else fail "unsupported dynamic type conversion" e.origin
    | .reference _ | .field .. | .index .. | .slice .. =>
      let selected ← Concurrent.selectSignal design ctx.owner e
      reads ctx selected.leaves
    | _ => fail "unsupported expression form" e.origin

/-- Bound the expanded tree before equality, dependency collection and
printing traverse shared subexpressions once for each occurrence. -/
private def spend : Nat → Nat → Formula n → Option Nat
  | 0, _, _ | _, 0, _ => none
  | _+1, k+1, .constant _ | _+1, k+1, .read .. => some k
  | _+1, k+1, .word _ _ pins => if pins.length ≤ k then some (k - pins.length) else none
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
