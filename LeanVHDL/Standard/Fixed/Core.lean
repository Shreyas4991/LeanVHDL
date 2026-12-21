/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Operations

/-!
# IEEE fixed-point values and binary scaling

Each position in a fixed-point array has weight two raised to its
VHDL index. A word retains those indices and all nine logic states.
Arithmetic decodes a binary word as an exact rational, and only the
operation that chooses a destination format can discard bits.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Fixed

/-- Verify each quoted public profile against a unique completion. The
remaining bodies are private helpers and nested error reporters. -/
def checkBodies : Except String Nat := do
  let signatures := (Standard.IEEE.fixedGenericPkg.find .subprogramDecl).map Numeric.profile
  let mut bodies := (Standard.IEEE.fixedGenericPkgBody.find .subprogramBody).map Numeric.profile
  for profile in signatures do
    unless bodies.contains profile do
      throw s!"missing FIXED_GENERIC_PKG body for {String.intercalate " " profile}"
    bodies := bodies.erase profile
  unless bodies.filterMap (·[1]?) == ["mins", "mine", "cleanvec", "cleanvec", "to_fixed",
      "to_fixed", "to_uns", "to_s", "round_up", "round_up", "round_fixed", "round_fixed",
      "to_ufixed", "skip_whitespace", "char2tribits", "oread_common", "errmes", "char2quadbits",
      "hread_common", "errmes", "calculate_string_boundry"] do
    throw "unexpected FIXED_GENERIC_PKG private subprogram or duplicate completion"
  return signatures.length

run_cmd
  if let .error message := checkBodies then Lean.throwError message

/-- A descending interval of binary exponents, inclusive at both ends. -/
structure Format where
  /-- Index of the most significant bit, including the sign bit for SFIXED. -/
  hi : Int
  /-- Index of the least significant bit. The quantum is 2^lo. -/
  lo : Int
  deriving BEq, Inhabited, Repr

/-- Number of elements, with zero for a null interval. -/
def Format.width (f : Format) : Nat := (f.hi - f.lo + 1).toNat

/-- Reject excessive shifts before constructing a power of two or allocating a vector. -/
def Format.check (f : Format) : Except String Unit := do
  if f.width > 100000 || f.hi.natAbs > 100000 || f.lo.natAbs > 100000 then
    throw s!"unsupported fixed-point range {f.hi} downto {f.lo}"

/-- Exact weight of a bit. Callers first check the format. -/
def weight (index : Int) : Rat :=
  if index < 0 then 1 / (2 ^ index.natAbs : Rat) else 2 ^ index.toNat

/-- Generic configuration of a single FIXED_GENERIC_PKG instance. -/
structure Policy where
  /-- Use nearest-even rounding when reducing precision. -/
  round : Bool := true
  /-- Clamp overflow to the nearest representable endpoint. -/
  saturate : Bool := true
  /-- Additional fractional positions evaluated before rounding REAL and division. -/
  guards : Nat := 3
  /-- Suppress only package warnings guarded by NO_WARNING. -/
  quiet : Bool := false
  deriving Inhabited

/-- Recover the four generic settings in declaration order. -/
def policy (values : List Value) : Except String Policy := do
  let [.enumeration r, .enumeration o, .number g, .enumeration q] := values
    | throw "invalid FIXED_GENERIC_PKG generic map"
  unless g.den == 1 && g.num >= 0 && g.num ≤ 100000 do
    throw "fixed_guard_bits outside the supported range"
  return ⟨r == 0, o == 0, g.num.toNat, q == 1⟩

/-- Signedness belongs to the nominal array type of the selected instance. -/
def signed? (library : Library) (type : TypeId) : Option Bool := do
  guard (!library.fixedScopes.isEmpty)
  let id ← library.types[type.index]?.bind (·.declaration)
  let d ← library.names.declarations[id.index]?
  guard (library.fixedScopes.contains d.scope)
  match d.name.key with
  | "id:unresolved_sfixed" => some true
  | "id:unresolved_ufixed" => some false
  | _ => none

/-- Retrieve the actual generic expressions of a fixed-point package. -/
def settings (library : Library) (id : DeclId) : Option (List Expr) := do
  let d ← library.names.declarations[id.index]?
  guard (library.fixedScopes.contains d.scope)
  let scope ← library.names.scopes[d.scope.index]?
  (scope.declarations.take 4).mapM fun param => do
    let .object obj ← library.bindings[param.index]?.join | none
    obj.initial

/-- One operand after overload selection. Array values store elements in source order. -/
structure Input where
  /-- Nominal type at the call site. -/
  type : TypeId
  /-- Scalar or array value. -/
  value : Value
  /-- Actual bounds for fixed-point arrays, including unconstrained parameters. -/
  format : Option Format := none
  /-- Left endpoint of an ascending fixed or floating word. INTEGER'LOW identifies an unbounded literal.
  Ascending words have no descending arithmetic format. -/
  ascendingLeft : Option Int := none
  deriving Inhabited

/-- A primitive result and the index range required by the next enclosing call. -/
structure Output extends Numeric.Outcome where
  /-- Diagnostics from scalar conversions precede the arithmetic operation. -/
  prior : List (Numeric.DiagnosticKind × String) := []
  /-- A fixed-point result preserves its scale through nested expressions. -/
  format : Option Format := none
  /-- Left endpoint for an ascending result, preserved by unary sign operations. -/
  ascendingLeft : Option Int := none

/-- The order of logic elements is the order of the declaration, including unknowns. -/
structure Word where
  /-- Binary exponents of the endpoints. -/
  format : Format
  /-- Logic elements from most to least significant. -/
  bits : List Value
  deriving Inhabited

/-- The null constants NAUF and NASF use the same bounds. -/
def empty : Word := ⟨⟨0, 1⟩, []⟩

/-- Raw IEEE logic enumeration position. -/
def bit (level : Logic) : Value := .enumeration level.index

/-- A fixed-point result, with its declared exponents. -/
def Word.output (w : Word) : Output := {value := .array w.bits, format := some w.format}

/-- Decode a fixed-point array with its actual bounds, validating the shape. -/
def Input.word (arg : Input) : Except String Word := do
  let .array xs := arg.value | throw "expected a vector"
  let some f := arg.format | throw "missing fixed-point bounds"
  f.check
  unless xs.length == f.width do throw "fixed-point operand length differs from its bounds"
  return ⟨f, xs⟩

/-- Integral parameter, including a negative fractional index. -/
def Input.integer (arg : Input) : Except String Int := do
  let .number n := arg.value | throw "expected an integer"
  unless n.den == 1 do throw "non-integral fixed-point index"
  return n.num

/-- Interpret an IEEE vector as an integer coefficient times its quantum. -/
def Word.number (w : Word) (signed : Bool) : Option Rat := do
  let coefficient ← Numeric.decode signed w.bits
  return Rat.ofInt coefficient * weight w.format.lo

/-- Inclusive bounds of the coefficient before binary scaling. -/
def limits (signed : Bool) (width : Nat) : Int × Int :=
  let n : Int := 2 ^ (if signed then width - 1 else width)
  (if signed then -n else 0, n - 1)

/-- Round both signs symmetrically. Exact halves go to the even integer. -/
def nearestEven (x : Rat) : Int :=
  let lower := x.floor
  let fraction := x - Rat.ofInt lower
  if fraction > 1/2 || (fraction == 1/2 && lower % 2 != 0) then lower + 1 else lower

/-- Divide toward zero at guard precision, then discard guard bits.
Dropping bits of a negative two's complement value rounds down. -/
def guarded (x : Rat) (guards : Nat) : Rat :=
  let scale := (2 : Rat) ^ guards
  let y := x * scale
  Rat.ofInt (if x < 0 then y.ceil else y.floor) / scale

/-- Encode a coefficient with the destination's overflow rule. -/
def encode (signed : Bool) (f : Format) (n : Int) (saturate : Bool := false) : Word :=
  let (low, high) := limits signed f.width
  ⟨f, Numeric.encode f.width (if saturate then max low (min high n) else n)⟩

/-- Quantize once at the destination binary point. Guard precision is
used for REAL conversions and division only. -/
def quantize (signed : Bool) (f : Format) (x : Rat) (p : Policy) (useGuards := false) : Word :=
  let scaled := x / weight f.lo
  let y := if useGuards then guarded scaled p.guards else scaled
  encode signed f (if p.round then nearestEven y else y.floor) p.saturate

/-- Sign or zero extend without losing weak and unknown logic levels. -/
def extend (w : Word) (signed : Bool) (f : Format) : Word :=
  let fill := if signed then w.bits.headD (bit .zero) else bit .zero
  let start := (w.format.hi - f.hi).toNat
  let leading := min f.width (f.hi - w.format.hi).toNat
  let bits := (w.bits.drop start).take (f.width - leading)
  ⟨f, List.replicate leading fill ++ bits ++ List.replicate (f.width - leading - bits.length) (bit .zero)⟩

/-- Reduction OR detects strong and weak ones, and reduction AND
detects strong and weak zeros, even in the presence of unknowns. -/
private def decisive (bits : List Value) (zero : Bool) : Bool :=
  if zero then bits.any fun b => b == bit .zero || b == bit .low
  else bits.any fun b => b == bit .one || b == bit .high

/-- Resize preserves existing logic positions. Saturation tests only discarded
high bits. Rounding examines the first lost bit and the remaining sticky bits. -/
def resize (w : Word) (signed : Bool) (f : Format) (p : Policy) : Word := Id.run do
  if w.bits.isEmpty || f.width == 0 then return empty
  let mut result := extend w signed f
  if p.saturate && w.format.hi > f.hi then
    let negative := signed && w.bits.head? != some (bit .zero)
    let overflow := if f.hi < w.format.lo then decisive w.bits false
      else
        let discarded := (w.bits.drop (if signed then 1 else 0)).take (w.format.hi - f.hi).toNat
        decisive discarded negative
    if overflow then
      let (low, high) := limits signed f.width
      return encode signed f (if negative then low else high)
  if p.round && f.lo > w.format.lo && f.lo ≤ w.format.hi + 1 then
    let lost := w.bits.drop (w.format.hi - f.lo + 1).toNat
    if lost.head? == some (bit .one) &&
        (result.bits.getLast? == some (bit .one) || decisive (lost.drop 1) false) then
      if let some raw := Numeric.decode signed result.bits then
        result := encode signed f (raw + 1) p.saturate
      else result := ⟨f, List.replicate f.width (bit .x)⟩
  return result

/-- Shared exponent rules for the high/low query functions and arithmetic results. -/
def resultFormat (op : String) (signed : Bool) (a b : Format) : Format :=
  let down := min a.lo b.lo
  let up := max a.hi b.hi
  match op with
  | "+" | "-" => ⟨up + 1, down⟩
  | "*" => ⟨a.hi + b.hi + 1, a.lo + b.lo⟩
  | "/" | "divide" => if signed then ⟨a.hi - b.lo + 1, a.lo - b.hi⟩
    else ⟨a.hi - b.lo, a.lo - b.hi - 1⟩
  | "1" | "reciprocal" => if signed then ⟨1 - a.lo, -a.hi⟩ else ⟨-a.lo, -a.hi - 1⟩
  | "r" | "rem" | "remainder" => ⟨min a.hi b.hi, down⟩
  | "m" | "mod" | "modulo" => ⟨if signed then b.hi else min a.hi b.hi, down⟩
  | "a" | "n" | "abs" | "negate" => ⟨if signed then a.hi + 1 else a.hi, a.lo⟩
  | "minimum" | "maximum" => ⟨up, down⟩
  | _ => a

end LeanVHDL.ResolvedCore.Semantic.Fixed
