/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Decimal
import LeanVHDL.Standard.Fixed.Core

/-!
# Conversions and sizing in IEEE fixed-point packages

The selected overload determines whether a vector is an integer,
a bit pattern, or a size template. The same conversion code is used
for explicit conversions and for scalar operands of mixed arithmetic.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Fixed

/-- Apply the optional trailing overflow, rounding and guard arguments.
Formal defaults have already been bound in the package instance. -/
def options (p : Policy) (args : List Input) (overflow := true) : Except String Policy := do
  if args.isEmpty then return p
  let mut rest := args
  let mut p := p
  if overflow then
    let some (Value.enumeration style) := rest.head?.map (·.value) | throw "expected overflow style"
    p := {p with saturate := style == 0}
    rest := rest.drop 1
  let some (Value.enumeration style) := rest.head?.map (·.value) | throw "expected rounding style"
  p := {p with round := style == 0}
  if let [g] := rest.drop 1 then
    let n ← g.integer
    unless 0 ≤ n && n ≤ 100000 do throw "guard_bits outside the supported range"
    return {p with guards := n.toNat}
  unless rest.length == 1 do throw "unexpected fixed-point conversion arguments"
  return p

/-- Select the range by a size template or by the two integer indices. -/
def destination (args : List Input) : Except String (Format × List Input) := do
  if let a :: more := args then
    if let some f := a.format then
      f.check
      return (f, more)
  let a :: b :: more := args | throw "missing fixed-point bounds"
  let f : Format := ⟨← a.integer, ← b.integer⟩
  f.check
  return (f, more)

/-- Attach a warning without losing the computed vector or its bounds. -/
def warn (p : Policy) (out : Output) (message : String) : Output :=
  if p.quiet then out else {out with message := some message}

/-- The package first checks the integer part and then rounds at the
requested precision. REAL conversion first forms a finite guard field. -/
def fromScalar (arg : Input) (signed : Bool) (f : Format) (p : Policy) :
    Except String Output := do
  f.check
  if f.width == 0 then return empty.output
  let .number n := arg.value | throw "expected an integer or REAL"
  let real := arg.type == Builtin.real || arg.type == Builtin.universalReal
  if !signed && n < 0 then
    return {(encode false f 0).output with
      kind := .reportError
      message := some s!"TO_UFIXED: Negative argument passed {Decimal.scientific n}"}
  let top := weight (if signed then f.hi else f.hi + 1)
  let overflow := n >= top || (signed && n < -top)
  let mut w := quantize signed f n p real
  if !real && n != 0 then
    -- INTEGER conversion builds the whole-number field before RESIZE.
    -- In wrap mode this also fixes the sign used for subsequent rounding.
    let full : Format := ⟨f.hi, 0⟩
    if full.width > 0 && !(overflow && p.saturate) then
      w := resize (encode signed full n.num) signed f p
  if overflow then
    let target := if signed then "TO_SFIXED" else "TO_UFIXED"
    let source := if real then "REAL" else if signed then "INTEGER" else "NATURAL"
    return warn p w.output s!"{target}({source}): vector truncated"
  return w.output

/-- MINE reports the sentinel index of a literal before any exponent
arithmetic. It substitutes zero for the unusable lower bound. -/
def unboundedMessage := " Unbounded number passed, was a literal used?"

/-- CLEANVEC signals a direction error, then the assignment to INVEC
copies the bits in positional order into a descending range. The package
returns a zero word for an unbounded literal with no usable indices. -/
private def ascendingResize (left : Int) (xs : List Value) (signed : Bool) (f : Format)
    (policy : Policy) : Except String Output := do
  if left == -2147483648 then
    return {(encode signed f 0).output with kind := .reportError, message := some unboundedMessage}
  let source : Format := ⟨left + xs.length - 1, left⟩
  source.check
  return {(resize ⟨source, xs⟩ signed f policy).output with
    kind := .assertionError
    message := some " Vector passed using a \"to\" range, expected is \"downto\""}

/-- Convert numeric values and reinterpret logic vectors. Only TO_SFIXED
from UFIXED inserts an extra zero sign bit without an explicit range. -/
def toFixed (op : String) (signed : Bool) (args : List Input) (p : Policy) :
    Except String Output := do
  let a :: more := args | throw "missing conversion operand"
  if more.isEmpty then
    let .array xs := a.value | throw "expected an array"
    if xs.isEmpty then return empty.output
    if let some f := a.format then
      let g : Format := ⟨f.hi + 1, f.lo⟩
      g.check
      return Word.output ⟨g, bit .zero :: xs⟩
    return Word.output ⟨⟨xs.length - 1, 0⟩, xs⟩
  let (f, styles) ← destination more
  let f := if op == "to_sfix" || op == "to_ufix" then
      Format.mk (f.hi - f.lo - 1) (-f.lo) else f
  f.check
  if f.width == 0 then return empty.output
  let policy ← options p styles
  match a.value with
  | .number _ => fromScalar a signed f policy
  | .array xs =>
    if xs.isEmpty then return empty.output
    if let some start := a.ascendingLeft then return ← ascendingResize start xs signed f policy
    if a.type == Builtin.logicVector then
      unless xs.length == f.width do
        let name := if op.endsWith "fix" then op.toUpper ++ " (STD_ULOGIC_VECTOR)" else op.toUpper ++ "(SLV)"
        return {empty.output with
          kind := .reportError
          message := some (name ++ " Vector lengths do not match.  " ++
            s!"Input length is {xs.length} and output will be {f.width} wide.")}
      return Word.output ⟨f, xs⟩
    let source := a.format.getD ⟨xs.length - 1, 0⟩
    source.check
    return (resize ⟨source, xs⟩ signed f policy).output
  | _ => throw "invalid fixed-point conversion operand"

/-- INTEGER conversion allocates one extra bit to retain a rounding carry.
The package returns zero with a warning for a nonbinary value. -/
def toScalar (op : String) (signed : Bool) (w : Word) (styles : List Input)
    (p : Policy) : Except String Output := do
  if w.bits.isEmpty then return {value := .number 0}
  let some n := w.number signed | do
    let name := if signed then "sfixed" else "ufixed"
    let zero := if op == "to_real" then "0.0" else "0"
    return warn p {value := .number 0} s!"{op.toUpper} ({name}): metavalue detected, returning {zero}"
  if op == "to_real" then return {value := .number n}
  if w.format.hi < -1 then return {value := .number 0}
  let narrowed := resize w signed ⟨w.format.hi + 1, 0⟩ (← options p styles)
  let domain := if signed then Builtin.signed else Builtin.unsigned
  let out ← Numeric.evaluate "to_integer" domain Builtin.integer [.array narrowed.bits]
  return {toOutcome := out}

/-- TO_UNSIGNED and TO_SIGNED return a zero-based descending numeric vector. -/
def toNumeric (signed : Bool) (w : Word) (args : List Input) (p : Policy) :
    Except String Output := do
  let size :: styles := args | throw "missing numeric vector size"
  let n ← match size.value with
    | .array xs => pure (Int.ofNat xs.length)
    | _ => size.integer
  let f : Format := ⟨n - 1, 0⟩
  f.check
  let word := resize w signed f (← options p styles)
  return {value := .array word.bits}

/-- Compute range queries without allocating an array. UFIX_HIGH and
UFIX_LOW take the total width. SFIX_HIGH and SFIX_LOW exclude the sign
bit from both width arguments, even though TO_SFIX includes it. -/
def query (op : String) (args : List Input) : Except String Output := do
  let bounds := fun (l r : Input) => do
    let a ← l.integer
    let b ← r.integer
    if op.contains "fixed" then return Format.mk a b
    let high := if op.startsWith "s" then a - b else a - b - 1
    return Format.mk high (-b)
  let (a, operation, b) ← match args with
    | [l,r,c,m,n] => pure (← bounds l r, c, ← bounds m n)
    | [l,c,r] => pure ((← l.word).format, c, (← r.word).format)
    | _ => throw "missing range query arguments"
  let .enumeration code := operation.value | throw "expected an operation character"
  let format := resultFormat (String.singleton (Char.ofNat code).toLower) (op.startsWith "s") a b
  return {value := .number (Rat.ofInt (if op.endsWith "high" then format.hi else format.lo))}

end LeanVHDL.ResolvedCore.Semantic.Fixed
