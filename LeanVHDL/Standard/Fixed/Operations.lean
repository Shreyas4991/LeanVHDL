/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Fixed.Arithmetic
import LeanVHDL.Standard.Fixed.Text

/-!
# Execution of the IEEE fixed-point interface

Elaboration and simulation dispatch the same resolved declarations here.
The result carries its own index range, so a nested call cannot accidentally
use the binary point of the final assignment target.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Fixed

/-- Return a position in the original range, including the out-of-range
sentinel specified separately for each direction. -/
def search (w : Word) (key : Value) (right : Bool) : Except String Output := do
  let .enumeration n := key | throw "expected a logic key"
  let some level := Logic.all[n]? | throw "invalid logic key"
  let mut result := if right then w.format.hi + 1 else w.format.lo - 1
  for v in w.bits, i in [:w.bits.length] do
    let .enumeration k := v | throw "invalid logic element"
    let some state := Logic.all[k]? | throw "invalid logic position"
    if Numeric.matchesLogic state level then
      result := w.format.hi - i
      if !right then break
  return {value := .number (Rat.ofInt result)}

/-- Operations that retain their binary point delegate to the IEEE vector
implementation after checking the fixed-point range constraints. -/
def structural (op : String) (signed : Bool) (args : List Input)
    (result : TypeId) (p : Policy) : Except String Output := do
  let some arg := args.find? (·.format.isSome) | throw "missing fixed-point operand"
  let w ← arg.word
  let f := w.format
  if op == "to_01" && w.bits.isEmpty then
    let name := if signed then "sfixed" else "ufixed"
    return warn p empty.output s!"TO_01({name}): null detected, returning NULL"
  if args.any (fun a => a.format.any (· != f)) then
    if op == "std_match" then
      return warn p {value := boolValue false} "STD_MATCH: L'RANGE /= R'RANGE, returning FALSE"
    return warn p (unknown f) s!"\"{op}\": Range error L'RANGE /= R'RANGE"
  let t := if signed then Builtin.signed else Builtin.unsigned
  let vector := result != Builtin.logic && result != Builtin.boolean
  let out ← Numeric.evaluate op t (if vector then t else result) (args.map (·.value))
  return {toOutcome := out, format := if vector then some f else none}

/-- All public fixed-point functions, selected after ordinary overload
resolution. The input type matters for conversions with a scalar result. -/
def evaluate (library : Library) (op : String) (result : TypeId) (args : List Input)
    (generics : List Value) : Except String Output := do
  let p ← policy generics
  if op.endsWith "_high" || op.endsWith "_low" then return ← query op args
  let signed := ((signed? library result).orElse fun _ =>
    args.findSome? (fun arg => signed? library arg.type)).getD false
  let first :: more := args | throw "missing fixed-point arguments"
  if args.any (·.ascendingLeft.isSome) then
    let resizing := op == "resize" && first.ascendingLeft.isSome && !more.any (·.ascendingLeft.isSome)
    let literal := args.all fun arg => arg.ascendingLeft.all (· == -2147483648)
    unless resizing || (literal && ["+", "-", "abs", "*", "/", "mod", "rem", "reciprocal",
        "minimum", "maximum", "=", "/=", "<", ">", "<=", ">="].contains op) do
      throw s!"{op} requires descending fixed-point operands"
  if op == "saturate" then
    let (f, _) ← destination args
    return (encode signed f (limits signed f.width).2).output
  if op.startsWith "from_" then return ← fromText op signed args
  if ["resize", "to_sfixed", "to_ufixed", "to_sfix", "to_ufix"].contains op then
    return ← toFixed op signed args p
  if ["not", "and", "nand", "or", "nor", "xor", "xnor", "to_01", "to_x01",
      "to_x01z", "to_ux01", "is_x", "std_match", "sll", "srl", "sla", "sra", "rol",
      "ror", "shift_left", "shift_right"].contains op then
    return ← structural op signed args result p
  if ["+", "-", "abs", "*", "/", "rem", "mod", "remainder", "modulo", "divide",
      "reciprocal", "minimum", "maximum", "=", "/=", "<", ">", "<=", ">="].contains op ||
      op.startsWith "?" then
    return ← arithmetic op signed args p
  let w ← first.word
  match op with
  | "to_slv" | "to_sulv" => return {value := .array w.bits}
  | "to_integer" | "to_real" => toScalar op signed w more p
  | "to_signed" | "to_unsigned" => toNumeric signed w more p
  | "to_string" | "to_hstring" | "to_ostring" =>
    let s ← formatText op signed w
    return {value := .array (s.toList.map fun c => .enumeration c.toNat)}
  | "is_negative" =>
    let sign :: _ := w.bits | throw "IS_NEGATIVE cannot index a null operand"
    return {value := boolValue (sign == bit .one || sign == bit .high)}
  | "scalb" =>
    let [amount] := more | throw "expected SCALB exponent"
    let exponent ← match amount.value with
      | .array xs => Numeric.evaluate "to_integer" Builtin.signed Builtin.integer [.array xs]
      | _ => pure ({value := amount.value} : Numeric.Outcome)
    let .number n := exponent.value | throw "expected an integer SCALB exponent"
    if w.bits.isEmpty then return {empty.output with message := exponent.message}
    let f : Format := ⟨w.format.hi + n.num, w.format.lo + n.num⟩
    f.check
    return {Word.output ⟨f, w.bits⟩ with message := exponent.message}
  | "find_leftmost" | "find_rightmost" =>
    let [key] := more | throw "missing search element"
    search w key.value (op == "find_rightmost")
  | _ => throw s!"unsupported fixed-point function {op}"

end LeanVHDL.ResolvedCore.Semantic.Fixed
