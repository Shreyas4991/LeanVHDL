/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Fixed.Core

/-!
# Scalar floating-point precision

VHDL REAL and user-defined floating-point types use binary64. Each
typed expression rounds once to nearest, breaking ties toward the even
significand. Exact rational storage keeps this independent of host
floating-point settings. Universal expressions keep their extra precision
until conversion. Physical quantities and IEEE array types have separate
evaluation rules.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Binary64

/-- Largest finite binary64 value, also the upper bound of STANDARD.REAL. -/
def maximum : Rat := Rat.ofInt ((2 ^ 53 - 1) * 2 ^ 971)

/-- Floor of the logarithm of a positive rational. -/
def log2 (x : Rat) : Int :=
  let k := Int.ofNat x.num.natAbs.log2 - x.den.log2
  if x < Fixed.weight k then k - 1 else k

/-- Use the subnormal spacing below the normal range and check overflow
both before rounding and when the significand carries into the exponent. -/
def quantize (x : Rat) : Except String Rat := do
  if x == 0 then return 0
  let m := if x < 0 then -x else x
  let e := log2 m
  if e > 1023 then throw "floating-point value outside REAL range"
  let quantum := Fixed.weight (max (-1022) e - 52)
  let n := Fixed.nearestEven (m / quantum)
  if e == 1023 && n == 2 ^ 53 then throw "floating-point value outside REAL range"
  return Rat.ofInt (if x < 0 then -n else n) * quantum

/-- Only scalar floating-point results cross this boundary. In particular
the rational payload of a TIME value is already in femtoseconds. -/
def typed (library : Library) (type : TypeId) (value : Value) : Except String Value := do
  let .number n := value | return value
  unless library.types[type.index]?.any (·.shape == .real) do return value
  return .number (← quantize n)

end LeanVHDL.ResolvedCore.Semantic.Binary64
