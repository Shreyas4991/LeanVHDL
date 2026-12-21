/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Fixed.Conversions

/-!
# Arithmetic and comparisons for SFIXED and UFIXED

Binary operations determine their return range from both operands
before any assignment takes place. Addition and multiplication retain
the full result. Division works at guard precision, while remainder
and modulus are exact integer operations at a common binary exponent.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Fixed

/-- Fill the result with X when an arithmetic operand cannot be decoded. -/
def unknown (f : Format) : Output :=
  Word.output ⟨f, List.replicate f.width (bit .x)⟩

/-- Scale both vectors to the same exponent before comparing their bits.
The numeric package provides the matching and don't-care relations. -/
private def relation (op : String) (signed : Bool) (a b : Word) (p : Policy) :
    Except String Output := do
  let matching := op.startsWith "?"
  let null := a.bits.isEmpty || b.bits.isEmpty
  if null && matching then
    return warn p {value := bit .x} s!"\"{op}\": null detected, returning X"
  if null || (!matching && ((a.number signed).isNone || (b.number signed).isNone)) then
    let reason := if null then "null argument" else "metavalue"
    let result := op == "/="
    return warn p {value := boolValue result}
      s!"\"{op}\": {reason} detected, returning {(toString result).toUpper}"
  let f := resultFormat "maximum" signed a.format b.format
  f.check
  let lhs := extend a signed f
  let rhs := extend b signed f
  let t := if signed then Builtin.signed else Builtin.unsigned
  let result := if matching then Builtin.logic else Builtin.boolean
  let out ← Numeric.evaluate op t result [.array lhs.bits, .array rhs.bits]
  return {toOutcome := out}

/-- A mixed INTEGER arithmetic overload converts at index zero. REAL and
comparison overloads use both endpoints of the vector. -/
private def mixed (arg : Input) (signed : Bool) (f : Format) (p : Policy)
    (arithmetic : Bool) : Except String (Word × List (Numeric.DiagnosticKind × String)) := do
  if arg.format.isSome then return (← arg.word, [])
  let whole := arithmetic && (arg.type == Builtin.integer || arg.type == Builtin.universalInteger)
  let f := if whole then {f with lo := 0} else f
  let result ← fromScalar arg signed f p
  let .array xs := result.value | throw "expected a fixed-point scalar conversion"
  return (⟨f, xs⟩, result.message.toList.map (result.kind, ·))

/-- The package reports division by zero and returns a saturated result
if execution continues. Signed remainder goes through unsigned magnitude. -/
private def byZero (op : String) (signed : Bool) (f : Format) (negative : Bool)
    (dividend : Format) (p : Policy) : Output :=
  let div := ["divide", "/", "reciprocal"].contains op
  let name := if div then (if signed then "DIVIDE(sfixed)" else "DIVIDE(ufixed)")
    else "remainder(ufixed)"
  -- RECIPROCAL discards the extra sign bit of DIVIDE. REM slices a
  -- negated magnitude, whereas MOD resizes it under the overflow policy.
  let modulo := signed && (op == "mod" || op == "modulo")
  let width := (min f.hi dividend.hi - f.lo + 1).toNat
  let magnitude := (2 : Int) ^ width - 1
  let value := if op == "reciprocal" then -1
    else if div then (limits signed f.width).2
    else if signed && negative then -magnitude else magnitude
  let out := (encode signed f value (modulo && p.saturate)).output
  {out with message := some (name ++ " Division by zero"), kind := .reportError}

/-- Arithmetic on two fixed operands, including negative dividends and
divisors. VHDL MOD has the sign of the divisor and REM the dividend. -/
private def binary (op : String) (signed : Bool) (a b : Word) (p : Policy) :
    Except String Output := do
  if ["=", "/=", "<", ">", "<=", ">="].contains op || op.startsWith "?" then
    return ← relation op signed a b p
  if a.bits.isEmpty || b.bits.isEmpty then return empty.output
  let f := resultFormat op signed a.format b.format
  f.check
  let (some l, some r) := (a.number signed, b.number signed) | return unknown f
  if ["/", "divide", "mod", "modulo", "rem", "remainder"].contains op && r == 0 then
    return byZero op signed f (l < 0) a.format p
  if op == "/" || op == "divide" then
    return (quantize signed f (l / r) {p with saturate := false} true).output
  if op == "mod" || op == "modulo" || op == "rem" || op == "remainder" then
    let x := (l / weight f.lo).num
    let y := (r / weight f.lo).num
    let rem := x.tmod y
    let adjust := (op == "mod" || op == "modulo") && rem != 0 && (rem < 0) != (y < 0)
    return (encode signed f (if adjust then rem + y else rem)).output
  let result ← match op with
    | "+" => pure (l + r)
    | "-" => pure (l - r)
    | "*" => pure (l * r)
    | "minimum" => pure (min l r)
    | "maximum" => pure (max l r)
    | _ => throw s!"unsupported fixed-point arithmetic {op}"
  return (encode signed f (result / weight f.lo).num).output

/-- An unbounded literal has no scale. ADD and SUBTRACT call MINE
once for the result, then RESIZE calls it again for the literal. The
comparisons and extrema use silent MINS for the result bounds. Other
arithmetic on such operands returns the package null word. -/
private def literalArithmetic (op : String) (signed : Bool) (args : List Input) (p : Policy) :
    Except String Output := do
  let issue := (Numeric.DiagnosticKind.reportError, unboundedMessage)
  let nullResult := {empty.output with prior := [issue]}
  let a :: b :: _ := args | return nullResult
  let some f := a.format.orElse (fun _ => b.format) | return nullResult
  let add := op == "+" || op == "-"
  let relation := ["=", "/=", "<", ">", "<=", ">="].contains op
  unless add || relation || op == "maximum" || op == "minimum" do return nullResult
  let dest : Format := ⟨if add then f.hi + 1 else f.hi, 0⟩
  dest.check
  if dest.width == 0 then return nullResult
  let align := fun (arg : Input) => do
    if arg.ascendingLeft.isSome then return encode signed dest 0
    return resize (← arg.word) signed dest p
  let x ← align a
  let y ← align b
  let prior := if add then [issue, issue] else [issue]
  if add then
    let (some l, some r) := (x.number signed, y.number signed) | return {(unknown dest) with prior}
    return {(encode signed dest (if op == "+" then l.num + r.num else l.num - r.num)).output with prior}
  return {(← binary op signed x y p) with prior}

/-- Evaluate unary and binary operators, including explicitly supplied
guard bits for DIVIDE and RECIPROCAL. -/
def arithmetic (op : String) (signed : Bool) (args : List Input) (p : Policy) :
    Except String Output := do
  if args.any (·.ascendingLeft.isSome) then return ← literalArithmetic op signed args p
  let first :: more := args | throw "missing fixed-point operand"
  if op == "reciprocal" || op == "abs" || (op == "-" && more.isEmpty) then
    let w ← first.word
    if w.bits.isEmpty then return empty.output
    let f := resultFormat (if op == "-" then "negate" else op) signed w.format w.format
    f.check
    let some n := w.number signed | return unknown f
    if op == "reciprocal" then
      if n == 0 then return byZero op signed f false w.format p
      let style ← options p more false
      return (quantize signed f (1 / n) {style with saturate := false} true).output
    let result := if op == "-" || n < 0 then -n else n
    return (encode signed f (result / weight f.lo).num).output
  let second :: styles := more | throw "missing right operand"
  let some f := first.format.orElse (fun _ => second.format) | throw "missing fixed-point argument"
  let exact := ["+", "-", "*", "/", "rem", "mod"].contains op
  let (a, left) ← mixed first signed f p exact
  let (b, right) ← mixed second signed f p exact
  let result ← binary op signed a b (← options p styles (signed && op == "modulo"))
  return {result with prior := left ++ right}

/-- Add at the finer quantum and split the most significant result bit
into the procedure's C_OUT parameter. -/
def addCarry (signed : Bool) (a b : Word) (carry : Value) :
    Except String (Word × Value) := do
  if a.bits.isEmpty || b.bits.isEmpty then return (empty, bit .zero)
  let f := resultFormat "maximum" signed a.format b.format
  f.check
  let (some l, some r, some c) := (a.number signed, b.number signed, Numeric.decode false [carry])
    | return (⟨f, List.replicate f.width (bit .x)⟩, bit .x)
  let raw := ((l + r) / weight f.lo).num + c
  let high :: rest := Numeric.encode (f.width + 1) raw | throw "missing carry"
  return (⟨f, rest⟩, high)

end LeanVHDL.ResolvedCore.Semantic.Fixed
