/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Binary64

/-!
# Decimal rendering of VHDL REAL values

TEXTIO and package diagnostics share a rational-to-decimal conversion.
Rounding is performed on the exact value at the requested precision.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Decimal

/-- Round once at the requested decimal place, retaining trailing zeros. -/
def fixed (n : Rat) (places : Nat) : String :=
  let scale := 10 ^ places
  let scaled := (n.num.natAbs * scale + n.den / 2) / n.den
  let digits := toString (scaled % scale)
  let padding := String.ofList (List.replicate (places - digits.length) '0')
  (if n < 0 then "-" else "") ++ toString (scaled / scale) ++ "." ++ padding ++ digits

/-- DIGITS = 0 selects a normalized mantissa. Keep up to 17 significant
digits so decimal input at that precision survives a read and write.
TO_STRING and WRITE require a signed exponent. IMAGE may omit it. -/
def scientific (n : Rat) (signedExponent := false) : String := Id.run do
  if n == 0 then return if signedExponent then "0.0e+0" else "0.0"
  let mut exp := Int.ofNat (toString n.num.natAbs).length - Int.ofNat (toString n.den).length
  let scale : Rat := 10 ^ exp.natAbs
  let mut mantissa := if exp < 0 then n * scale else n / scale
  if -1 < mantissa && mantissa < 1 then
    mantissa := mantissa * 10
    exp := exp - 1
  -- Choose a short rounded mantissa that reads back to this word.
  let factor := n / mantissa
  let mut text := fixed mantissa 16
  for places in [1:18] do
    let unit := (10 : Rat) ^ places
    let rounded := Rat.ofInt (Fixed.nearestEven (mantissa * unit)) / unit
    if (Binary64.quantize (rounded * factor)).toOption == some n then
      text := fixed rounded places
      break
  if text.startsWith "10." || text.startsWith "-10." then
    text := if n < 0 then "-1.0" else "1.0"
    exp := exp + 1
  let trimmed := (text.dropEndWhile (· == '0')).toString
  let suffix := if signedExponent && exp ≥ 0 then "e+" ++ toString exp
    else if exp == 0 then "" else "e" ++ toString exp
  return trimmed ++ (if trimmed.endsWith "." then "0" else "") ++ suffix

end LeanVHDL.ResolvedCore.Semantic.Decimal
