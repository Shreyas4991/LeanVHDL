/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Semantic.Model

/-!
# Execution of IEEE.STD_LOGIC_1164 functions

These operations implement the package's array loops over values stored in
declaration order. A scalar and a vector retain distinct nominal types even
when a vector contains one bit. Operators use the tables compiled from the
package body. Edge tests need signal history and run in the simulator.
-/

namespace LeanVHDL.ResolvedCore.Semantic.IEEE

/-- Check the typed profiles accepted by the specialized package evaluator. -/
def signature (op : String) (args : List TypeId) (result : TypeId) : Bool :=
  let s := Builtin.logic
  let v := Builtin.logicVector
  let b := Builtin.bit
  let bv := Builtin.bitVector
  match op with
  | "and" | "or" | "nand" | "nor" | "xor" | "xnor" =>
    (result == s && (args == [s,s] || args == [v])) ||
    (result == v && [[v,v], [s,v], [v,s]].contains args)
  | "not" => args == [result] && [s,v].contains result
  | "sll" | "srl" | "rol" | "ror" => args == [v,Builtin.integer] && result == v
  | "resolved" => args == [v] && result == s
  | "to_bit" => args == [s,b] && result == b
  | "to_bitvector" => args == [v,b] && result == bv
  | "to_stdulogic" => args == [b] && result == s
  | "to_stdlogicvector" | "to_stdulogicvector" => [[bv], [v]].contains args && result == v
  | "to_01" => ([[s,s], [b,s]].contains args && result == s) ||
      ([[v,s], [bv,s]].contains args && result == v)
  | "to_x01" | "to_x01z" | "to_ux01" =>
    ([[s], [b]].contains args && result == s) || ([[v], [bv]].contains args && result == v)
  | "??" | "rising_edge" | "falling_edge" => args == [s] && result == Builtin.boolean
  | "is_x" => [[s], [v]].contains args && result == Builtin.boolean
  | "to_string" => [[s], [v]].contains args && result == Builtin.string
  | "to_ostring" | "to_hstring" => args == [v] && result == Builtin.string
  | _ => false

/-- Decode one checked enumeration position. BIT and STD_ULOGIC have
different positions for the same two binary levels. -/
private def level (bit : Bool) (value : Value) : Option Logic := do
  let .enumeration n := value | none
  if bit then
    guard (n < 2)
    return if n == 0 then .zero else .one
  Logic.all[n]?

/-- Return a value in the declaration order of STD_ULOGIC. -/
private def encode (a : Logic) : Value := .enumeration a.index

/-- Apply the selected operator to scalars, paired elements or a broadcast
scalar. A null vector reduction returns the appropriate identity. -/
private def logical (op : String) (values : List Value) : Option Value := do
  if op == "not" then
    match values with
    | [.array xs] => return .array ((← xs.mapM (level false)).map fun item => encode item.not)
    | [item] => return encode (← level false item).not
    | _ => return ← none
  let operation ← Logic.operator? op
  let pair := fun a b => do
    return encode (operation.finish (operation.combine (← level false a) (← level false b)))
  match values with
  | [.array xs] =>
    let bits ← xs.mapM (level false)
    let result := bits.reverse.foldl (fun acc item => operation.combine item acc) operation.initial
    return encode (operation.finish result)
  | [.array xs, .array ys] =>
    guard (xs.length == ys.length)
    return .array (← (xs.zip ys).mapM fun (a,b) => pair a b)
  | [.array xs, b] => return .array (← xs.mapM (pair · b))
  | [a, .array ys] => return .array (← ys.mapM (pair a))
  | [a,b] => pair a b
  | _ => none

/-- Negative distances reverse direction. Bound the amount of zero filling
by the vector length even when the shift distance is a large INTEGER. -/
def shift (op : String) (xs : List Value) (distance : Int) (zero : Value) : List Value := Id.run do
  if xs.isEmpty then return []
  let left := (op == "sll" || op == "sla" || op == "rol") != (distance < 0)
  if op == "rol" || op == "ror" then
    let amount := distance.natAbs % xs.length
    let n := if left then amount else xs.length - amount
    return xs.drop n ++ xs.take n
  let n := min xs.length distance.natAbs
  let fill := if op == "sla" || op == "sra" then
      if left then xs.getLastD zero else xs.headD zero
    else zero
  let padding := List.replicate n fill
  return if left then xs.drop n ++ padding else padding ++ xs.take (xs.length - n)

/-- Equality in §9.2.3 treats a dash as a wildcard before testing for U.
A known mismatch controls a vector comparison even when another pair is unknown. -/
def matchingEquality (a b : Logic) : Logic :=
  if a == .dc || b == .dc then .one
  else if a == .u || b == .u then .u
  else if a.toX01 == .x || b.toX01 == .x then .x
  else if a.toX01 == b.toX01 then .one else .zero

/-- Scalar matching order uses a different dash rule from equality.
The compound relations are defined in terms of the two tables and logic gates. -/
private def matchingScalar (op : String) (a b : Logic) : Logic :=
  let equal := matchingEquality a b
  let less := if a == .dc || b == .dc then Logic.x
    else if a == .u || b == .u then .u
    else if a.toX01 == .x || b.toX01 == .x then .x
    else if a.toX01 == .zero && b.toX01 == .one then .one else .zero
  match op with
  | "?=" => equal
  | "?/=" => equal.not
  | "?<" => less
  | "?<=" => less.or equal
  | "?>" => (less.or equal).not
  | _ => less.not

/-- Return the matching value and any recoverable assertion. The return
type identifies the two-state or nine-state element even for user arrays. -/
def matching (op : String) (result : TypeId) (values : List Value) :
    Option (Value × Option String) := do
  let bit := result == Builtin.bit
  let pack := fun (state : Logic) => if bit then Value.enumeration (if state == .one then 1 else 0) else encode state
  match values with
  | [.array xs, .array ys] =>
    guard (op == "?=" || op == "?/=")
    if xs.length != ys.length then
      return (pack (if op == "?=" then .zero else .one),
        some "parameters of '?=' array operator are not of the same length")
    let mut equal := Logic.one
    for x in xs, y in ys do
      equal := equal.and (matchingEquality (← level bit x) (← level bit y))
    return (pack (if op == "?=" then equal else equal.not), none)
  | [x,y] =>
    let a ← level bit x
    let b ← level bit y
    let invalid := op != "?=" && op != "?/=" && (a == .dc || b == .dc)
    let issue := if invalid then some "STD_LOGIC_1164: '-' operand for matching ordering operator" else none
    return (pack (matchingScalar op a b), issue)
  | _ => none

/-- Format binary, octal or hex digits. A group of Zs remains Z, including
a partial leading group. A mixed group with a nonbinary level yields X. -/
private def digits (xs : List Logic) (size : Nat) : String := Id.run do
  if size == 1 then return String.ofList (xs.map Logic.toChar)
  let pad := if xs.head? == some .z then Logic.z else .zero
  let mut rest := List.replicate ((size - xs.length % size) % size) pad ++ xs
  let mut text := ""
  for _ in [:rest.length / size] do
    let group := (rest.take size).map Logic.toX01Z
    rest := rest.drop size
    if group.all (· == .z) then text := text.push 'Z'
    else if group.any (fun item => item == .x || item == .z) then text := text.push 'X'
    else
      let n := group.foldl (fun n item => 2 * n + if item == .one then 1 else 0) 0
      text := text.push "0123456789ABCDEF".toList[n]!
  return text

/-- Convert a vector positionally. TO_01 replaces the entire result when
any element is unknown. TO_BITVECTOR substitutes XMAP per element. -/
private def convert (op : String) (xs : List Logic) (extra : List Value) : Option (List Value) := do
  match op with
  | "to_bit" | "to_bitvector" =>
    let [fallback] := extra | none
    return xs.map fun item => match item.toX01 with
      | .zero => .enumeration 0
      | .one => .enumeration 1
      | _ => fallback
  | "to_01" =>
    let [fallback] := extra | none
    if xs.any (·.toX01 == .x) then return List.replicate xs.length fallback
    return xs.map (fun item => encode item.toX01)
  | "to_x01" => return xs.map (fun item => encode item.toX01)
  | "to_x01z" => return xs.map (fun item => encode item.toX01Z)
  | "to_ux01" => return xs.map (fun item => encode item.toUX01)
  | "to_stdulogic" | "to_stdlogicvector" | "to_stdulogicvector" => return xs.map encode
  | _ => none

/-- Execute one pure operation after overload resolution. The result type
distinguishes scalar values from reductions and vector conversions. -/
def evaluate (op : String) (domain result : TypeId) (values : List Value) : Option Value := do
  if ["not", "and", "nand", "or", "nor", "xor", "xnor"].contains op then
    return ← logical op values
  if ["sll", "srl", "rol", "ror"].contains op then
    let [.array xs, .number n] := values | none
    guard (n.den == 1)
    return .array (shift op xs n.num (encode .zero))
  let first :: extra := values | none
  let raw := match first with | .array xs => xs | item => [item]
  let xs ← raw.mapM (level (domain == Builtin.bit || domain == Builtin.bitVector))
  match op with
  | "resolved" => return encode (Logic.resolve xs)
  | "is_x" => return .enumeration (if xs.any (·.toX01 == .x) then 1 else 0)
  | "??" => return .enumeration (if xs.head?.any (·.toX01 == .one) then 1 else 0)
  | "to_string" | "to_ostring" | "to_hstring" =>
    let size := if op == "to_string" then 1 else if op == "to_ostring" then 3 else 4
    return .array ((digits xs size).toList.map fun c => .enumeration c.toNat)
  | _ =>
    let converted ← convert op xs extra
    if result == Builtin.logicVector || result == Builtin.bitVector then return .array converted
    converted.head?

end LeanVHDL.ResolvedCore.Semantic.IEEE
