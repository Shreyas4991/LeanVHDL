/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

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
Rounding can carry into the next exponent. -/
def scientific (n : Rat) : String := Id.run do
  if n == 0 then return "0.0"
  let mut exp := Int.ofNat (toString n.num.natAbs).length - Int.ofNat (toString n.den).length
  let scale : Rat := 10 ^ exp.natAbs
  let mut mantissa := if exp < 0 then n * scale else n / scale
  if -1 < mantissa && mantissa < 1 then
    mantissa := mantissa * 10
    exp := exp - 1
  let mut text := fixed mantissa 16
  if text.startsWith "10." || text.startsWith "-10." then
    text := fixed (mantissa / 10) 16
    exp := exp + 1
  let trimmed := (text.dropEndWhile (· == '0')).toString
  let suffix := if exp == 0 then "" else "e" ++ toString exp
  return trimmed ++ (if trimmed.endsWith "." then "0" else "") ++ suffix

end LeanVHDL.ResolvedCore.Semantic.Decimal
