/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Floating.Core

/-!
# Arithmetic and ordering for IEEE floating-point words

Operations use the wider exponent and fraction independently. Class
handling precedes finite arithmetic so that a signed zero or a NaN
never enters an integer division. Mixed operands are converted at
the floating operand's precision before the operation.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Floating

open Fixed (Input Output Format Word bit)

/-- Apply the optional rounding, guard, classification and subnormal parameters. -/
def options (p : Policy) (args : List Input) : Except String Policy := do
  match args with
  | [] => return p
  | [c,d] => return {p with check := flag c, denorm := flag d}
  | [r,c,d] => return {p with round := ← rounding r.value, check := flag c, denorm := flag d}
  | [r,g,c,d] =>
    let n ← g.integer
    unless 0 ≤ n && n ≤ 100000 do throw "invalid floating-point guard count"
    return {p with round := ← rounding r.value, guards := n.toNat, check := flag c, denorm := flag d}
  | _ => throw "invalid floating-point operation parameters"

/-- The more precise common range used by the binary and ternary functions. -/
def common (a b : Format) : Format := ⟨max a.hi b.hi, min a.lo b.lo⟩

/-- Reclassify operands after converting mixed INTEGER and REAL values. -/
private def operand (a : Input) (f : Format) (p : Policy) : Except String Word := do
  if a.format.isSome then return ← a.word
  let .number n := a.value | throw "expected a numeric operand"
  let n ← if a.type == Builtin.real || a.type == Builtin.universalReal then realValue n else pure n
  let .array xs := (encode f n p).value | throw "expected a converted word"
  return ⟨f, xs⟩

/-- CLASSFP checks direction and minimum field widths before decoding. -/
def badRangeMessage := "CLASSFP: Floating point number detected with a bad range"

/-- The package's MINE function maps INTEGER'LOW to zero after reporting
an unbounded operand. Never negate that sentinel or allocate a vector
using it as a fraction width. Comparisons other than EQ additionally
call UNORDERED, which classifies both inputs when error checking is on. -/
def exceptionalPair (op : String) (a b : Input) (p : Policy) : Except String (Option Output) := do
  let arithmetic := ["+", "-", "*", "/", "rem", "mod", "add", "subtract", "multiply",
    "divide", "dividebyp2", "remainder", "modulo"].contains op
  let relation := ["=", "/=", ">", "<", "<=", ">=", "eq", "ne", "gt", "lt", "le", "ge"].contains op
  let matching := ["?=", "?/=", "?<", "?>", "?<=", "?>="].contains op
  unless arithmetic || relation || matching do return none
  let literal := fun (x : Input) => x.ascendingLeft == some (-2147483648)
  let unbounded := literal a || literal b
  let short := fun (x : Input) => x.format.any (·.width < 7)
  unless unbounded || short a || short b do return none
  let message := " Unbounded number passed, was a literal used?"
  let mut prior := if unbounded then [(Numeric.DiagnosticKind.reportError, message)] else []
  if matching then return some {value := bit .x, prior}
  if relation then
    if p.check && op != "=" && op != "eq" then
      for input in [a, b] do
        if literal input then prior := prior ++ [(.reportError, message)]
        if input.ascendingLeft.isSome || input.format.any (fun f => f.lo > -3 || f.hi < 3) then
          prior := prior ++ [(.reportError, badRangeMessage)]
    return some {value := boolValue (op == "/=" || op == "ne"), prior}
  let bounds := fun (x : Input) => do
    if let some f := x.format then return f
    let some left := x.ascendingLeft | throw "missing FLOAT array bounds"
    let .array xs := x.value | throw "expected a floating-point vector"
    return Format.mk (left + xs.length - 1) left
  let result := common (← bounds a) (← bounds b)
  let f := if unbounded then {result with lo := 0} else result
  if f.width == 0 then return some {Fixed.empty.output with prior}
  f.check
  return some {Fixed.unknown f with prior}

/-- Preserve the raw bits of an unchanged format, including NaN payloads. -/
def resize (w : Word) (f : Format) (p : Policy) (denormIn : Bool) : Except String Output := do
  validate f
  if f == w.format && denormIn == p.denorm then return w.output
  let a ← decode w {p with denorm := denormIn}
  if a.cls == .isX then return Fixed.unknown f
  if a.nan then
    if f.hi ≥ w.format.hi && f.lo ≤ w.format.lo then
      let some raw := Numeric.decode false w.bits | return Fixed.unknown f
      let payload := raw.toNat % unit w.format * 2 ^ (w.format.lo - f.lo).toNat
      return pack f (w.bits.head? == some (bit .one)) (top f) payload
    return qnan f
  if a.zero && (f.hi < w.format.hi || f.lo > w.format.lo) then return pack f false 0 0
  if a.inf then return infinity f a.neg
  return encode f a.value p a.neg

/-- Ordered comparison after the caller has ruled out NaNs and unknowns. -/
private def order (a b : Number) : Ordering :=
  if a.inf || b.inf then compare a.cls.ctorIdx b.cls.ctorIdx
  else if a.value < b.value then .lt else if b.value < a.value then .gt else .eq

/-- Advance one encoding in the requested direction, crossing signed zero
and the subnormal boundary without a conversion through REAL. -/
private def nextAfter (a b : Number) (x : Word) (p : Policy) : Output := Id.run do
  let f := x.format
  if a.cls == .nan || b.cls == .nan then return pack f false (top f) (unit f / 2)
  if a.nan || b.nan then return qnan f
  let cmp := order a b
  if cmp == .eq then return x.output
  if a.zero then return pack f (cmp == .gt) 0 1
  let some raw := Numeric.decode false x.bits | return Fixed.unknown f
  let away := (cmp == .gt) == a.neg
  let n := if away then raw + 1 else raw - 1
  if n == 2 ^ (f.width - 1) then return pack f false 0 0
  let out := (Fixed.encode false f n).output
  if away && n.toNat % ((top f + 1) * unit f) == top f * unit f && !p.quiet then
    return {out with message := some "FP_NEXTAFTER: NextAfter overflow"}
  return out

/-- FLOAT_GENERIC_PKG compares resized STD_ULOGIC_VECTORs. A definite
mismatch forces the conjunction to zero even if another bit is U or X.
NUMERIC_STD has its own reduction with different unknown propagation. -/
private def vectorMatch (left right : Value) : Except String Logic := do
  let .array xs := left | throw "expected a floating-point vector"
  let .array ys := right | throw "expected a floating-point vector"
  unless xs.length == ys.length do throw "unequal widths after floating-point resize"
  let mut result := Logic.one
  for x in xs, y in ys do
    let (.enumeration i, .enumeration j) := (x, y) | throw "expected logic values"
    let (some l, some r) := (Logic.all[i]?, Logic.all[j]?) | throw "invalid logic code"
    if l == .dc || r == .dc then continue
    let equal := if l == .u || r == .u then Logic.u
      else if l.toX01 == .x || r.toX01 == .x then .x
      else if l.toX01 == r.toX01 then .one else .zero
    result := result.and equal
  return result

/-- Evaluate Boolean and matching relations. The matching equality
operators use the IEEE vector relation for unknown and don't-care bits. -/
private def relation (op : String) (a b : Number) (x y : Word) (f : Format)
    (p : Policy) : Except String Output := do
  let unordered := a.nan || b.nan || a.cls == .isX || b.cls == .isX
  if op == "unordered" then return {value := boolValue unordered}
  if op == "maximum" || op == "minimum" then
    let takeLeft := (!unordered && order a b == .gt) == (op == "maximum")
    return ← resize (if takeLeft then x else y) f p p.denorm
  let matching := op.startsWith "?"
  let name := if matching then (op.drop 1).toString else op
  if matching && (a.cls == .isX || b.cls == .isX) then
    if name == "=" || name == "/=" then
      if a.nan || b.nan then return {value := bit (if name == "=" then .zero else .one)}
      let l ← resize x f p p.denorm
      let r ← resize y f p p.denorm
      let equal ← vectorMatch l.value r.value
      return {value := bit (if name == "=" then equal else equal.not)}
    if x.bits.contains (bit .dc) || y.bits.contains (bit .dc) then
      return {value := bit .x, kind := .reportError, message := some s!" \"{op}\": '-' found in compare string"}
    return {value := bit .x}
  let o := order a b
  let result ← match name with
    | "eq" | "=" => pure (!unordered && o == .eq)
    | "ne" | "/=" => pure (unordered || o != .eq)
    | "lt" | "<" => pure (!unordered && o == .lt)
    | "le" | "<=" => pure (!unordered && o != .gt)
    | "gt" | ">" => pure (!unordered && o == .gt)
    | "ge" | ">=" => pure (!unordered && o != .lt)
    | _ => throw s!"unsupported floating-point relation {op}"
  return {value := if matching then bit (if result then .one else .zero) else boolValue result}

/-- Division by zero returns an infinity when the severity limit permits
the process to continue. Zero divided by zero instead yields QNANFP. -/
private def zeroDivision (op : String) (f : Format) (neg : Bool) : Output :=
  let name := if op == "/" then "DIVIDE" else op.toUpper
  {infinity f neg with kind := .reportError, message := some s!"{name}: Floating Point divide by zero"}

/-- Collapse all discarded low bits into the last retained position.
The package also forwards that sticky bit separately to NORMALIZE. -/
private def jam (q : Nat) (sticky : Bool) : Nat :=
  if sticky && q % 2 == 0 then q + 1 else q

/-- Align magnitudes before subtraction. This matters when an explicit
guard count of zero lets the sticky bit affect the retained coefficient. -/
private def sum (a b : Number) (sign : Bool) (f : Format) (p : Policy) : Output := Id.run do
  let ea := binade f a
  let eb := binade f b
  let quantum := Fixed.weight (max ea eb + f.lo - p.guards)
  let swap := ea < eb || (ea == eb && magnitude a < magnitude b)
  let (large, small, negative) := if swap then (magnitude b, magnitude a, sign)
    else (magnitude a, magnitude b, a.neg)
  let shifted := small / quantum
  let sticky := ea != eb && (shifted.den != 1 || shifted.floor % 2 == 1)
  let l := (large / quantum).floor
  let r := Int.ofNat (jam shifted.floor.toNat sticky)
  let q := if a.neg == sign then l + r else l - r
  let n := Rat.ofInt (if negative then -q else q) * quantum
  return encode f n p (a.zero && b.zero && a.neg && sign) (sticky && p.guards > 0)

/-- Compute a finite or exceptional binary result. The exact quotient
remainder supplies sticky information below the last retained bit. -/
private def binary (op : String) (a b : Number) (f : Format) (p : Policy) : Output := Id.run do
  if a.nan || b.nan then return qnan f
  let neg := a.neg != b.neg
  let p := if p.guards == 0 then {p with round := .zero} else p
  if ["+", "-", "add", "subtract"].contains op then
    let sub := op == "-" || op == "subtract"
    let sign := b.neg != sub
    if a.inf && b.inf && a.neg != sign then return qnan f
    if a.inf then return infinity f a.neg
    if b.inf then return infinity f sign
    return sum a b sign f p
  if op == "*" || op == "multiply" then
    if (a.inf && b.zero) || (a.zero && b.inf) then return qnan f
    if a.inf || b.inf then return infinity f neg
    return encode f (a.value * b.value) p neg
  if ["rem", "mod", "remainder", "modulo"].contains op then
    if a.inf || b.zero then return qnan f
    if b.inf then return pack f false 0 0
    -- Align the divisor into the dividend's finite guard register
    -- before REM. MOD applies its sign correction to that remainder.
    let modulo := op == "mod" || op == "modulo"
    let quantum := Fixed.weight (binade f a + f.lo - p.guards)
    let divisor := (magnitude b / quantum).floor
    if divisor == 0 then return pack f (modulo && a.neg) 0 0
    let rem := Rat.ofInt ((magnitude a / quantum).floor % divisor) * quantum
    let rem := if a.neg then -rem else rem
    let value := if modulo && neg && rem != 0 then rem + b.value else rem
    return encode f value p a.neg
  if (a.zero && b.zero) || (a.inf && b.inf) then return qnan f
  if b.zero then return zeroDivision op f neg
  if a.inf then return infinity f neg
  if b.inf || a.zero then return pack f neg 0 0
  if op == "dividebyp2" then
    let r := if b.neg then -b.value else b.value
    let power := Fixed.weight (log2 r)
    let out := encode f (a.value / (if b.neg then -power else power)) {p with round := .zero}
    if r != power then
      return {out with kind := .assertionError, message := some "DIVIDEBYP2: Dividebyp2 called with a non power of two divisor"}
    return out
  -- SHORT_DIVIDE supplies a sticky one even on exact halfway quotients.
  return encode f (a.value / b.value) p false (p.guards > 0)

/-- MAC aligns the product and addend in a finite unsigned register.
The carry and guard positions belong to the register even when the two
signs differ. Its subtraction wraps at the register width before the
final normalization. -/
private def mac (a b c : Number) (f : Format) (p : Policy) : Output := Id.run do
  if c.cls == .isX then return Fixed.unknown f
  if a.nan || b.nan || c.nan || (a.inf && b.zero) || (a.zero && b.inf) then return qnan f
  let neg := a.neg != b.neg
  if a.inf || b.inf || c.inf then return infinity f neg
  let ea := binade f a
  let eb := binade f b
  let ec := binade f c
  -- The product normalizes at most one subnormal operand.
  let correction := if !b.zero && [Class.posDenormal, .negDenormal].contains b.cls then eb - log2 (magnitude b)
    else if !a.zero && [Class.posDenormal, .negDenormal].contains a.cls then ea - log2 (magnitude a)
    else 0
  let ep := ea + eb - correction
  let shift := ep - ec
  let width := precision f + p.guards
  let quantum := Fixed.weight (max ep ec - width)
  let product := magnitude a * magnitude b / quantum
  let addend := magnitude c / quantum
  let tiny := shift < f.lo
  let x := if tiny then 0 else product.floor.toNat
  let y := addend.floor.toNat
  let swap := shift < 0 || (shift == 0 && x > y)
  let sticky := if tiny then product != 0
    else product.den != 1 || addend.den != 1 || (shift > 0 && y % 2 == 1)
  let (main, other, sign) := if swap then (y, jam x sticky, c.neg) else (x, jam y sticky, neg)
  let modulus := 2 ^ (width + 2)
  let raw := if neg == c.neg then main + other else main + modulus - other
  let n := Rat.ofInt (raw % modulus) * quantum
  let p := if p.guards == 0 then {p with round := .zero} else p
  return encode f (if sign then -n else n) p sign sticky

/-- Select the common format, apply operation-specific policy parameters
and dispatch binary, ternary or unary arithmetic. -/
def arithmetic (op : String) (args : List Input) (p : Policy) : Except String Output := do
  let first :: more := args | throw "missing floating-point operand"
  if op == "sqrt" || op == "reciprocal" then
    let x ← first.word
    let f := x.format
    let p ← options p more
    let a ← decode x p
    if a.cls == .isX then return Fixed.unknown f
    if a.nan then return qnan f
    if op == "sqrt" then
      if a.zero then return pack f a.neg 0 0
      if a.neg then return qnan f
      if a.inf then return infinity f false
      return sqrt f a p
    if a.inf then return pack f false 0 0
    if a.zero then return zeroDivision op f false
    -- RECIPROCAL stores -expon-3 at the original signed width.
    -- The most positive input binade wraps the intermediate exponent.
    if binade f a == bias f then return infinity f a.neg
    let p := if p.guards == 0 then {p with round := .zero} else p
    return encode f (1 / a.value) p false (p.guards > 0)
  let second :: rest := more | throw "missing floating-point right operand"
  let some base := first.format.orElse (fun _ => second.format) | throw "missing floating-point format"
  validate base
  let x ← operand first base p
  let y ← operand second base p
  let f := common x.format y.format
  let p ← options p (if op == "mac" then rest.drop 1 else rest)
  let a ← decode x p
  let b ← decode y p
  if ["=", "/=", ">", "<", "<=", ">=", "eq", "ne", "gt", "lt", "le", "ge", "minimum",
      "maximum", "unordered"].contains op || op.startsWith "?" then
    return ← relation op a b x y f p
  if a.cls == .isX || b.cls == .isX then return Fixed.unknown f
  if op == "nextafter" then return nextAfter a b x p
  if op == "mac" then
    let c :: _ := rest | throw "missing MAC addend"
    let w ← c.word
    return mac a b (← decode w p) (common f w.format) p
  unless ["+", "-", "*", "/", "add", "subtract", "multiply", "divide", "dividebyp2",
      "rem", "mod", "remainder", "modulo"].contains op do throw s!"unknown floating-point operation {op}"
  return binary op a b f p

end LeanVHDL.ResolvedCore.Semantic.Floating
