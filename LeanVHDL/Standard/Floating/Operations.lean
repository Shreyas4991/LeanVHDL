/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Floating.Conversions
import LeanVHDL.Standard.Floating.Text

/-!
# Execution of FLOAT_GENERIC_PKG functions

The analyzer resolves the overload and binds default arguments before
dispatch. Evaluation uses the same package constants and actual array
bounds in elaboration and simulation.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Floating

open Fixed (Input Output Format Word bit)

/-- Produce one of the six exceptional or zero constants by size. -/
private def special (op : String) (args : List Input) : Except String Output := do
  let (f, _) ← destination args
  match op with
  | "nanfp" => return pack f false (top f) (unit f / 2)
  | "qnanfp" => return qnan f
  | "pos_inffp" | "neg_inffp" => return infinity f (op == "neg_inffp")
  | "zerofp" | "neg_zerofp" => return pack f (op == "neg_zerofp") 0 0
  | _ => throw s!"unknown floating-point constant {op}"

/-- Adjust the exponent by a signed integer without allocating an
unbounded power of two for an out-of-range shift. -/
private def scale (w : Word) (args : List Input) (p : Policy) : Except String Output := do
  let amount :: styles := args | throw "missing SCALB exponent"
  let p ← options p styles
  let a ← decode w p
  let f := w.format
  if a.cls == .isX then return Fixed.unknown f
  if a.nan then return qnan f
  if a.zero then return pack f a.neg 0 0
  let n ← match amount.value with
    | .array xs =>
      let some i := Numeric.decode true xs | throw "nonbinary SCALB exponent"
      pure i
    | _ => amount.integer
  let x := if a.inf then Fixed.weight (bias f + 1) * (if a.neg then -1 else 1) else a.value
  let k := log2 (if x < 0 then -x else x) + n
  if k > bias f then return infinity f a.neg
  if k < -bias f + f.lo then return pack f a.neg 0 0
  return encode f (x * Fixed.weight n) {p with round := .zero}

/-- LOGB returns the exponent of the most significant nonzero bit.
The signed overload narrows it to the input's exponent width. -/
private def exponentOf (w : Word) (result : TypeId) (p : Policy) : Except String Output := do
  let a ← decode w p
  let f := w.format
  let e := if a.nan || a.cls == .isX then 0 else if a.zero then -bias f
    else if a.inf then -bias f - 1 else log2 (if a.neg then -a.value else a.value)
  let v := Value.number (Rat.ofInt e)
  if result == Builtin.integer then return {value := v}
  let out ← Numeric.evaluate "to_signed" Builtin.integer result [v, .number (Rat.ofInt f.hi)]
  return {toOutcome := out}

/-- These operations preserve or replace the sign bit directly. -/
private def signOperation (op : String) (w : Word) (more : List Input) : Except String Output := do
  if w.bits.isEmpty && (op == "-" || op == "abs") then return Fixed.empty.output
  let sign :: rest := w.bits | throw "missing floating-point sign bit"
  if op == "is_negative" then return {value := boolValue (sign == bit .high || sign == bit .one)}
  if op == "copysign" then
    let [y] := more | throw "missing COPYSIGN operand"
    let s :: _ := (← y.word).bits | throw "missing source sign"
    -- COPYSIGN returns a concatenation with INTEGER'low as its first
    -- index. Only an assignment to a constrained object reindexes it.
    return {value := .array (s :: rest), ascendingLeft := some (-2147483648)}
  let some raw := Numeric.decode false w.bits | do
    if op == "-" then return Fixed.unknown w.format
    return Word.output ⟨w.format, bit .zero :: List.replicate rest.length (bit .x)⟩
  let high := (2 : Int) ^ rest.length
  let n := if op == "abs" then raw % high else (raw + high) % (2 * high)
  return (Fixed.encode false w.format n).output

/-- CLASSFP reports malformed ranges and returns ISX. The conversion functions
then produce zeros for scalar destinations or unknown bits for vector destinations. -/
private def badRangeConversion (op : String) (args : List Input) : Except String Output := do
  let out ← match op with
    | "classfp" => pure ({value := .enumeration Class.isX.ctorIdx} : Output)
    | "to_integer" | "to_real" => pure {value := .number 0}
    | "to_signed" | "to_unsigned" =>
      let size :: _ := args | throw "missing conversion size"
      let count ← match size.value with
        | .array xs => pure (Int.ofNat xs.length)
        | _ => size.integer
      unless count ≥ 0 && count ≤ 100000 do throw "unsupported vector length"
      pure {value := .array (List.replicate count.toNat (bit .x))}
    | "to_sfixed" | "to_ufixed" =>
      let (f, _) ← Fixed.destination args
      f.check
      pure (Fixed.unknown f)
    | _ => throw "invalid CLASSFP conversion"
  return {out with kind := .reportError, message := some badRangeMessage}

/-- Evaluate an explicitly bound call. Fixed-point conversions use the
type of the actual package supplied to the formal FIXED_PKG. -/
def evaluate (library : Library) (op : String) (result : TypeId) (args : List Input)
    (generics : List Value) : Except String Output := do
  let p ← policy generics
  if ["zerofp", "neg_zerofp", "nanfp", "qnanfp", "pos_inffp", "neg_inffp"].contains op then
    return ← special op args
  if op == "normalize" then return ← normalize args p
  let a :: more := args | throw "missing floating-point input"
  if isFloat library a.type && (a.ascendingLeft.isSome || a.format.any (fun f => f.hi < 3 || f.lo > -3)) &&
      ["classfp", "to_integer", "to_real", "to_signed", "to_unsigned", "to_sfixed", "to_ufixed"].contains op then
    return ← badRangeConversion op more
  if let b :: _ := more then
    if isFloat library a.type && isFloat library b.type then
      if let some out ← exceptionalPair op a b p then return out
  if let some start := a.ascendingLeft then
    let .array xs := a.value | throw "expected a floating-point vector"
    if op == "to_slv" || op == "to_sulv" then return {value := a.value}
    if op == "to_hstring" || op == "to_ostring" then
      -- These functions iterate from VALUE'LOW to VALUE'HIGH.
      let s ← formatText op ⟨⟨xs.length - 1, 0⟩, xs.reverse⟩
      return {value := .array (s.toList.map fun c => .enumeration c.toNat)}
    if op == "abs" || (op == "-" && more.isEmpty) then
      -- The package changes ARG'HIGH, the last element for an ascending word.
      let out ← signOperation op ⟨⟨Int.ofNat xs.length - 1, 0⟩, xs.reverse⟩ []
      let .array bits := out.value | throw "missing sign result"
      return {value := .array bits.reverse, ascendingLeft := some start}
    throw s!"{op} requires a descending floating-point format"
  if op == "to_float" then return ← toFloat library a more p
  if op == "realtobits" then
    let .number n := a.value | throw "expected a real"
    return {value := (encode ⟨11,-52⟩ (← realValue n) p).value}
  if op == "bitstoreal" then
    let .array xs := a.value | throw "expected a vector"
    unless xs.length == 64 do throw "BITSTOREAL requires 64 bits"
    let b := fun v => ({type := Builtin.boolean, value := boolValue v} : Input)
    return ← scalar "to_real" ⟨⟨11,-52⟩, xs⟩ [b p.check, b p.denorm] p
  if op.startsWith "from_" then
    let (f, _) ← destination more
    let s ← text a.value
    let (some w, _) := readText op f s | do
      let out := Word.output ⟨f, List.replicate f.width (bit .u)⟩
      return {out with message := some s!"{op}: Bad string {s}", kind := .assertionError}
    return w.output
  if ["not", "and", "nand", "or", "nor", "xor", "xnor", "to_01", "to_x01",
      "to_x01z", "to_ux01", "is_x", "std_match"].contains op then
    return ← Fixed.structural op false args result {quiet := p.quiet && op != "std_match"}
  if ["+", "*", "/", "rem", "mod", "add", "subtract", "multiply", "divide", "dividebyp2",
      "remainder", "modulo", "mac", "sqrt", "reciprocal", "=", "/=", ">", "<", "<=", ">=",
      "eq", "ne", "gt", "lt", "le", "ge", "minimum", "maximum", "unordered", "nextafter"].contains op ||
      op.startsWith "?" || (op == "-" && !more.isEmpty) then
    return ← arithmetic op args p
  let w ← a.word
  match op with
  | "to_slv" | "to_sulv" => return {value := .array w.bits}
  | "to_string" | "to_hstring" | "to_ostring" =>
    let s ← formatText op w
    return {value := .array (s.toList.map fun c => .enumeration c.toNat)}
  | "find_leftmost" | "find_rightmost" =>
    let [key] := more | throw "missing search element"
    Fixed.search w key.value (op == "find_rightmost")
  | "abs" | "-" | "copysign" | "is_negative" => signOperation op w more
  | "classfp" | "isnan" | "finite" =>
    let check := more.head?.map flag |>.getD p.check
    let n ← decode w {p with check}
    if op == "classfp" then return {value := .enumeration n.cls.ctorIdx}
    -- The VHDL-2008 FINITE body tests specifically for the infinity classes.
    return {value := boolValue (if op == "finite" then n.inf else n.nan)}
  | "logb" => exponentOf w result p
  | "scalb" => scale w more p
  | "resize" | "to_float32" | "to_float64" | "to_float128" => resizing op w more p
  | "to_real" | "to_integer" => scalar op w more p
  | "to_ufixed" | "to_sfixed" => toFixed (op == "to_sfixed") w more p
  | "to_signed" | "to_unsigned" => numeric (op == "to_signed") w more p
  | _ => throw s!"unsupported floating-point function {op}"

end LeanVHDL.ResolvedCore.Semantic.Floating
