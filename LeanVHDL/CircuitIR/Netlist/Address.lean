/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Bits
import LeanVHDL.CircuitIR.Netlist.Temporaries

/-!
# Address decoding and access to circuit wires

All signal and local memory operations share one address decoder. Each
condition selects a concrete VHDL name. Static selection then handles
range direction, nested fields and the order of the scalar lanes.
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
  /-- Encoding shared by literals and elaborated objects. -/
  encoding : StateEncoding := .binary
  /-- Discrete values bound by the enclosing FOR loops. -/
  params : Parameters := []
  /-- Product bound for the remaining nested iterations. -/
  budget : Nat := checked.design.limits.evaluationFuel
  /-- Bounds bound at the current call site. -/
  shapes : Shapes := []
  /-- Signal formals refer to the caller's actual targets. -/
  targets : List (DeclId × Concurrent.Selected) := []
  /-- Active body identities prevent recursion through a completion. -/
  active : List DeclId := []
  /-- Statement lowering supplies a bounded runner for pure function bodies. -/
  invoke : Option (DeclId → List Expr → List (List (Formula n)) → Origin → Result (List (Formula n))) := none

/-- Resolve all physical wires of a typed selection in source order. -/
def Context.wires (ctx : Context n) (leaves : List Concurrent.SignalLeaf) (read := true) :
    Result (List (Fin n × PortInfo)) :=
  leaves.flatMapM fun leaf => do
    return (← lanes ctx.nets leaf read).map fun (pin,info) => (pin.cast ctx.size,info)

/-- Select leaves using the caller's scope and static index rules. -/
def Context.select (ctx : Context n) (e : Expr) : Result (List (Fin n)) := do
  let selected ← Concurrent.selectSignal ctx.checked.design ctx.owner e
  return (← ctx.wires selected.leaves).map (·.1)

/-- Read the primitive associated with the resolved overload. -/
def Context.op (ctx : Context n) (callee : Callee) : Result String :=
  operator ctx.checked.design.program.behavior.library callee

/-- A static shift or scalar arithmetic operand must be independent of signal values. -/
def integer (ctx : Context n) (e : Expr) : Result Int := do
  if e.staticness == .dynamic then fail "dynamic integer operand" e.origin
  let .number v ← Concurrent.evaluate ctx.checked.design ctx.owner e
    | fail "expected an integer" e.origin
  if v.den != 1 then fail "non-integral operand" e.origin
  return v.num

/-- Conversion between signed and unsigned views preserves the bit positions. -/
def signedType (t : TypeId) : Bool := t == Builtin.signed || t == Builtin.bitSigned

/-- Bounds of an integer-valued object at this particular instance. -/
private def integerBounds (ctx : Context n) (e : Expr) : Result (Int × Int) := do
  let s ← Concurrent.inferExpressionSubtype ctx.checked.design ctx.owner e
  let some r := s.scalarRange | return Fixed.limits true 32
  let (some l,some h) := (rank? r.left,rank? r.right) | fail "invalid integer range" e.origin
  return (min l h,max l h)

/-- Recover the vector supplying a dynamic integer conversion. An integer
subtype wrapper may only be dropped if it admits the whole source range. -/
def integerSource (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (e : Expr) : Result (Bool × List (Formula n)) := do
  let (term, sid) := match e.term with
    | .checkSubtype id v => (v.term, some id)
    | other => (other, none)
  if let .reference _ := term then
    let bits ← lower e
    let (lo,hi) ← integerBounds ctx e
    let signed := lo < 0
    let size := if signed then 32 else hi.toNat.log2 + 1
    unless bits.length == 32 do fail "invalid integer representation" e.origin
    return (signed,bits.drop (32 - size))
  let .call f [arg] := term | fail "expected an integer vector conversion" e.origin
  unless (← ctx.op f) == "to_integer" && Builtin.numericVector arg.type do
    fail "expected to_integer on a numeric vector" e.origin
  let bits ← lower arg
  let signed := signedType arg.type
  if bits.isEmpty || bits.length > (if signed then 32 else 31) then
    fail "conversion may exceed the INTEGER range" e.origin
  if let some id := sid then
    let d := ctx.checked.design
    let subtype ← Concurrent.specialize d ctx.owner id
    let accepts := Concurrent.valueInSubtype d.program.behavior.library d.limits.maxDepth subtype
    let (lo, hi) := Fixed.limits signed bits.length
    unless accepts (.number (Rat.ofInt lo)) && accepts (.number (Rat.ofInt hi)) do
      fail "integer subtype excludes a possible input" e.origin
  return (signed, bits)

/-- An affine index over a vector conversion, optionally reduced modulo a depth. -/
private structure Address (n : Nat) where
  /-- Binary representation before the index offset. -/
  bits : List (Formula n)
  /-- Lowest possible integer represented by the vector. -/
  low : Int
  /-- Highest possible integer represented by the vector. -/
  high : Int
  /-- Signed offset added to the converted value. -/
  offset : Int := 0
  /-- Descending address mapping when the vector is subtracted. -/
  reverse : Bool := false

/-- Determine the entire address domain before constructing a decoder. -/
private def address (ctx : Context n) (lower : Expr → Result (List (Formula n))) :
    Nat → Expr → Result (Address n)
  | 0, e => fail "address nesting limit" e.origin
  | fuel+1, e => do
    let visit := address ctx lower fuel
    match e.term with
    | .checkSubtype id v =>
      let a ← visit v
      let d := ctx.checked.design
      let t ← Concurrent.specialize d ctx.owner id
      let accepts := Concurrent.valueInSubtype d.program.behavior.library d.limits.maxDepth t
      unless accepts (.number (Rat.ofInt a.low)) && accepts (.number (Rat.ofInt a.high)) do
        fail "index subtype excludes a possible address" e.origin
      return a
    | .reference _ =>
      let (low,high) ← integerBounds ctx e
      let (_,bits) ← integerSource ctx lower e
      return {bits,low,high}
    | .call f [x,y] =>
      let op ← ctx.op f
      if op == "mod" then
        let a ← visit x
        let m ← integer ctx y
        unless m > 0 && a.low >= 0 && !a.reverse && a.offset == 0 do
          fail "expected a natural address and positive constant modulus" e.origin
        if a.high < m then return a
        let bits ← binaryBits "mod" true false a.bits (integerBits m a.bits.length) e.origin
        return {bits, low := 0, high := m - 1}
      unless op == "+" || op == "-" do fail "unsupported address arithmetic" e.origin
      if x.staticness != .dynamic && op == "-" then
        let k ← integer ctx x
        let a ← visit y
        return {a with low := k - a.high, high := k - a.low, offset := k - a.offset, reverse := !a.reverse}
      let (v,k) := if x.staticness == .dynamic then (x,y) else (y,x)
      let a ← visit v
      let delta := (if op == "+" then 1 else -1) * (← integer ctx k)
      return {a with low := a.low + delta, high := a.high + delta, offset := a.offset + delta}
    | _ =>
      let (signed,bits) ← integerSource ctx lower e
      let (low,high) := Fixed.limits signed bits.length
      return {bits, low, high}

/-- A statically selected name and the condition under which it is chosen. -/
abbrev Selection (n : Nat) := Option (Formula n) × Expr

/-- Combine independent dimensions without duplicating an unconditional enable. -/
private def both : Option (Formula n) → Option (Formula n) → Option (Formula n)
  | none, x | x, none => x
  | some x, some y => some (.binary .and x y)

/-- Expand exactly the reachable indices. Out-of-bounds inputs are errors even
when adding a default mux arm would produce a deterministic binary output. -/
private def indices (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (bounds : Concurrent.Bounds) (e : Expr) : Result (List (Selection n)) := do
  if e.staticness != .dynamic then return [(none,e)]
  let d := ctx.checked.design
  let a ← address ctx lower d.limits.maxDepth e
  let (some l,some r) := (rank? bounds.left,rank? bounds.right) | fail "invalid bounds" e.origin
  unless a.low >= min l r && a.high <= max l r && bounds.length.getD 0 > 0 do
    fail "address can exceed the array bounds" e.origin
  let len := (a.high - a.low + 1).toNat
  if len > d.limits.maxLeaves then fail "address decoder exceeds design limit" e.origin
  return (List.range len).map fun (i : Nat) =>
    let k := a.low + i
    let raw := if a.reverse then a.offset - k else k - a.offset
    (some (equalBits a.bits (integerBits raw a.bits.length)),
      {e with term := .literal (.number (Rat.ofInt k)), staticness := .local})

/-- Expand a multidimensional index in source order. -/
private def indexedNames (ctx : Context n) (lower : Expr → Result (List (Formula n)))
    (base e : Expr) (args : List Expr) : Result (List (Selection n)) := do
  let d := ctx.checked.design
  let shape ← match base.term with
    | .reference id => match ctx.shapes.lookup id with
      | some shape => pure shape
      | none => Concurrent.inferExpressionSubtype d ctx.owner base
    | _ => Concurrent.inferExpressionSubtype d ctx.owner base
  unless args.length == shape.indices.length do fail "missing index bounds" e.origin
  let mut rows : List (Option (Formula n) × List Expr) := [(none,[])]
  for i in args, b in shape.indices do
    let choices ← indices ctx lower b i
    if rows.length * choices.length > d.limits.maxLeaves then fail "too many addresses" e.origin
    rows := rows.flatMap fun (c,xs) => choices.map fun (test,k) => (both c test,k :: xs)
  return rows.map fun (c,xs) => (c,{e with term := .index base xs.reverse})

/-- Rebuild the static parts outside a dynamic subscript before routing. -/
def selections (ctx : Context n) (lower : Expr → Result (List (Formula n))) :
    Nat → Expr → Result (List (Selection n))
  | 0, e => fail "selection exceeds nesting limit" e.origin
  | fuel+1, e => do
    let visit := selections ctx lower fuel
    let wrap := fun (base : Expr) (build : Expr → Term) => do
      return (← visit base).map fun (test,v) => (test,{e with term := build v})
    match e.term with
    | .index b args =>
      let mut result := []
      for (test,base) in ← visit b do
        let items ← indexedNames ctx lower base e args
        result := result ++ items.map fun (c,x) => (both test c,x)
      return result
    | .field b f => wrap b (.field · f)
    | .slice b r => wrap b (.slice · r)
    | _ => return [(none,e)]

end LeanVHDL.CircuitIR.Netlist.Lowering
