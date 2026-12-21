/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Fixed.Operations

/-!
# Floating-point formats and exact rounding

FLOAT_GENERIC_PKG uses the array bounds to locate the sign, exponent
and fraction. Finite values are dyadic rationals. A separate sign
preserves negative zero. Classification and NaN payload conventions
come from the embedded VHDL package.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Floating

open Fixed (Input Output Format Word bit)

/-- Pair the quoted public profiles with their completions exactly once. -/
def checkBodies : Except String Nat := do
  let signatures := (Standard.IEEE.floatGenericPkg.find .subprogramDecl).map Numeric.profile
  let mut bodies := (Standard.IEEE.floatGenericPkgBody.find .subprogramBody).map Numeric.profile
  for profile in signatures do
    unless bodies.contains profile do
      throw s!"missing FLOAT_GENERIC_PKG completion for {String.intercalate " " profile}"
    bodies := bodies.erase profile
  unless bodies.filterMap (·[1]?) == ["mine", "gen_expon_base", "log2", "log2", "test_boundary",
      "check_round", "fp_round", "break_number", "float_to_unsigned", "smallfract", "short_divide",
      "onedivy", "\"=\"", "\">\"", "skip_whitespace", "check_punctuation", "fix_colon"] do
    throw "unexpected FLOAT_GENERIC_PKG private subprogram or duplicate completion"
  return signatures.length

run_cmd
  if let .error message := checkBodies then Lean.throwError message

/-- Identify the nominal array type of an embedded floating-point instance. -/
def isFloat (library : Library) (type : TypeId) : Bool := Id.run do
  if library.floatScopes.isEmpty then return false
  let some id := library.types[type.index]?.bind (·.declaration) | return false
  let some d := library.names.declarations[id.index]? | return false
  return library.floatScopes.contains d.scope && d.name.key == "id:unresolved_float"

/-- The first seven generics are values. The last is a package, whose
types have already been bound during specialization. -/
def settings (library : Library) (id : DeclId) : Option (List Expr) := do
  let d ← library.names.declarations[id.index]?
  guard (library.floatScopes.contains d.scope)
  let scope ← library.names.scopes[d.scope.index]?
  (scope.declarations.take 7).mapM fun param => do
    let .object obj ← library.bindings[param.index]?.join | none
    obj.initial

/-- Rounding directions in the order of FIXED_FLOAT_TYPES.ROUND_TYPE. -/
inductive Rounding where
  | nearest | up | down | zero
  deriving BEq, Inhabited

/-- Decode a resolved rounding enumeration. -/
def rounding (value : Value) : Except String Rounding :=
  match value with
  | .enumeration 0 => pure .nearest
  | .enumeration 1 => pure .up
  | .enumeration 2 => pure .down
  | .enumeration 3 => pure .zero
  | _ => throw "invalid floating-point rounding direction"

/-- Runtime settings of the selected instance, after any call overrides. -/
structure Policy where
  /-- Direction used when discarding precision. -/
  round : Rounding := .nearest
  /-- Recognize all-ones exponents as exceptional. -/
  check : Bool := true
  /-- Interpret zero-exponent nonzero fractions as subnormal. -/
  denorm : Bool := true
  /-- Guard positions requested by the caller. -/
  guards : Nat := 3
  /-- Suppress package warnings when NO_WARNING is true. -/
  quiet : Bool := false
  deriving Inhabited

/-- Decode the generic constants in declaration order. -/
def policy (values : List Value) : Except String Policy := do
  let [_, _, r, .enumeration d, .enumeration c, .number g, .enumeration q] := values
    | throw "invalid FLOAT_GENERIC_PKG generic map"
  unless g.den == 1 && g.num >= 0 && g.num ≤ 100000 do throw "invalid floating-point guard count"
  return ⟨← rounding r, c == 1, d == 1, g.num.toNat, q == 1⟩

/-- Extract a previously type-checked boolean. -/
def flag (a : Input) : Bool := a.value == .enumeration 1

/-- Bound shifts and allocation before computing any power of two. -/
def validate (f : Format) : Except String Unit := do
  unless 3 ≤ f.hi && f.hi ≤ 17 && -16384 ≤ f.lo && f.lo ≤ -3 do
    throw s!"unsupported floating-point range {f.hi} downto {f.lo}"

/-- Fraction width, excluding the implicit leading bit. -/
def precision (f : Format) : Nat := (-f.lo).toNat

/-- Value of the implicit bit in units of the final fraction bit. -/
def unit (f : Format) : Nat := 2 ^ precision f

/-- Bias of the exponent field. -/
def bias (f : Format) : Int := 2 ^ (f.hi.toNat - 1) - 1

/-- Unsigned field of all exponent bits set. -/
def top (f : Format) : Nat := 2 ^ f.hi.toNat - 1

/-- Construct the three fields in descending index order. -/
def pack (f : Format) (neg : Bool) (exp frac : Nat) : Output :=
  let n := ((if neg then 2 ^ f.hi.toNat else 0) + exp) * unit f + frac
  (Fixed.encode false f n).output

/-- Class names correspond exactly to VALID_FPSTATE in the VHDL declaration. -/
inductive Class where
  | nan | quietNan | negInf | negNormal | negDenormal | negZero
  | posZero | posDenormal | posNormal | posInf | isX
  deriving BEq, Inhabited, Repr

/-- A decoded operand preserves the sign of zero and the distinction
between unknown logic, the two NaN classes, and infinities. -/
structure Number where
  /-- Classification before arithmetic. -/
  cls : Class
  /-- Signed exact value for finite operands. -/
  value : Rat := 0
  deriving Inhabited

/-- Negative finite, infinite or zero operand. -/
def Number.neg (n : Number) : Bool := n.cls.ctorIdx ≥ 2 && n.cls.ctorIdx ≤ 5

/-- Either infinity. -/
def Number.inf (n : Number) : Bool := n.cls == .negInf || n.cls == .posInf

/-- Both package NaN encodings are unordered. -/
def Number.nan (n : Number) : Bool := n.cls == .nan || n.cls == .quietNan

/-- Both signs of zero compare equal. -/
def Number.zero (n : Number) : Bool := n.cls == .negZero || n.cls == .posZero

/-- Decode a validated word. NORMALIZE treats exponents as biased;
CLASSFP calls the payload with its top bit set NAN. -/
def decode (w : Word) (p : Policy) : Except String Number := do
  let f := w.format
  validate f
  let some raw := Numeric.decode false w.bits | return ⟨.isX, 0⟩
  let high := raw.toNat / unit f
  let neg := high > top f
  let e := high % (top f + 1)
  let m := raw.toNat % unit f
  if p.check && e == top f then
    if m == 0 then return ⟨if neg then .negInf else .posInf, 0⟩
    return ⟨if m ≥ unit f / 2 then .nan else .quietNan, 0⟩
  if e == 0 && m == 0 then return ⟨if neg then .negZero else .posZero, 0⟩
  let cls := if e == 0 then (if neg then Class.negDenormal else .posDenormal)
    else if neg then .negNormal else .posNormal
  let subnormal := e == 0 && p.denorm
  let exponent := (if subnormal then 1 else Int.ofNat e) - bias f + f.lo
  let n := Rat.ofInt (m + if subnormal then 0 else unit f) * Fixed.weight exponent
  return ⟨cls, if neg then -n else n⟩

/-- Package quiet NaN, with the least significant payload bit set. -/
def qnan (f : Format) : Output := pack f false (top f) 1

/-- Both signed infinities share the all-ones exponent. -/
def infinity (f : Format) (neg : Bool) : Output := pack f neg (top f) 0

/-- Floor of the binary logarithm of a positive rational. -/
def log2 (x : Rat) : Int :=
  let k := Int.ofNat x.num.natAbs.log2 - x.den.log2
  if x < Fixed.weight k then k - 1 else k

/-- Decide the rounding increment from an exact comparison with the
halfway point. A sticky bit distinguishes an exact tie from a larger tail. -/
def increment (mode : Rounding) (neg : Bool) (q : Nat) (half : Ordering)
    (lost : Bool) : Bool :=
  match mode with
  | .nearest => half == .gt || (half == .eq && q % 2 == 1)
  | .up => !neg && lost
  | .down => neg && lost
  | .zero => false

/-- Round a nonnegative rational in units of the destination quantum. -/
def rounded (mode : Rounding) (neg : Bool) (x : Rat) (sticky := false) : Nat :=
  let q := x.floor.toNat
  let tail := x - (q : Rat)
  let half := if tail > 1/2 || (sticky && tail == 1/2) then Ordering.gt
    else if tail == 1/2 then .eq else .lt
  if increment mode neg q half (sticky || tail != 0) then q + 1 else q

/-- Encode a magnitude after rounding once. A carry may promote a
subnormal to normal, or the largest finite exponent to infinity. -/
def finish (f : Format) (neg : Bool) (exponent : Int) (q : Nat) : Output :=
  let e := exponent + bias f
  if e ≥ top f then infinity f neg
  else if q < unit f then pack f neg 0 q
  else if q ≥ 2 * unit f then pack f neg (e + 1).toNat 0
  else pack f neg e.toNat (q - unit f)

/-- Quantize an exact value. Arithmetic uses a separate zero sign because
the rational zero has no sign. -/
def encode (f : Format) (x : Rat) (p : Policy) (negativeZero := false) (sticky := false) : Output := Id.run do
  let neg := x < 0 || (x == 0 && negativeZero)
  if x == 0 then return pack f neg 0 0
  let magnitude := if x < 0 then -x else x
  let exponent := log2 magnitude
  if exponent > bias f then return infinity f neg
  let low := (if p.denorm then 1 else 0) - bias f
  if exponent < (if p.denorm then low + f.lo - 1 else low) then return pack f neg 0 0
  let exponent := max exponent low
  let scaled := magnitude / Fixed.weight (exponent + f.lo)
  return finish f neg exponent (rounded p.round neg scaled sticky)

/-- At the IEEE floating-package boundary, STANDARD.REAL has binary64
precision. Quantize using integer arithmetic, even on a host without
hardware IEEE support. Arithmetic directly on FLOAT128 bypasses this. -/
def realValue (x : Rat) : Except String Rat := do
  if x == 0 then return 0
  let m := if x < 0 then -x else x
  let e := log2 m
  if e > 1023 then throw "floating-point value outside REAL range"
  let quantum := Fixed.weight (max (-1022) e - 52)
  let n := Fixed.nearestEven (m / quantum)
  if e == 1023 && n == 2 ^ 53 then throw "floating-point value outside REAL range"
  return Rat.ofInt (if x < 0 then -n else n) * quantum

/-- Nonnegative magnitude of a finite value. -/
def magnitude (a : Number) : Rat := if a.neg then -a.value else a.value

/-- Subnormals share a binade in BREAK_NUMBER. -/
def binade (f : Format) (a : Number) : Int :=
  if a.zero then 1 - bias f else max (1 - bias f) (log2 (magnitude a))

/-- SQRT uses the package's fixed-point Newton iteration. Each quotient
has four more fractional positions than the iteration register. Keep
the intermediate truncations even when a real square root would round
to a different last bit. -/
def sqrt (f : Format) (a : Number) (p : Policy) : Output := Id.run do
  let e := binade f a
  let places := precision f + p.guards
  let factor := (2 : Rat) ^ places
  let fact := a.value / Fixed.weight (2 * (e / 2))
  let mut guess := (fact + 1) / 2
  for _ in [:places / 4 + 1] do
    let quotient := fact / guess * factor * 16
    let rounded := Fixed.nearestEven (Rat.ofInt (quotient * 8).floor / 8)
    guess := Rat.ofInt ((guess * factor + Rat.ofInt rounded / 16) / 2).floor / factor
  let mode := if p.guards == 0 then Rounding.zero else p.round
  return encode f (guess * Fixed.weight (e / 2)) {p with round := mode}

end LeanVHDL.ResolvedCore.Semantic.Floating
