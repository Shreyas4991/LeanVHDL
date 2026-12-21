/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.Floating.Core

/-!
# Real elementary functions for VHDL

The IEEE.MATH_REAL interface declares rounding, powers, logarithms and
circular and hyperbolic functions. Rational arithmetic suffices for
rounding and remainder. Elementary functions cross a binary64 boundary
once in each direction. Domain errors carry both an assertion and the
package's fallback result. UNIFORM runs as an ordinary VHDL procedure.
-/

namespace LeanVHDL.ResolvedCore.Semantic.MathReal

/-- Verify each declaration against its embedded completion before enabling
native functions. Only the four private helpers may remain unmatched. -/
def checkBodies : Except String Nat := do
  let signatures := (Standard.IEEE.mathReal.find .subprogramDecl).map Numeric.profile
  let mut bodies := (Standard.IEEE.mathRealBody.find .subprogramBody).map Numeric.profile
  for profile in signatures do
    unless bodies.contains profile do
      throw s!"missing MATH_REAL completion for {String.intercalate " " profile}"
    bodies := bodies.erase profile
  unless bodies.filterMap (·[1]?) == ["power_of_2_series", "cordic", "ilogb", "ldexp"] do
    throw "unexpected private MATH_REAL subprogram or duplicate completion"
  return signatures.length

run_cmd
  if let .error message := checkBodies then Lean.throwError message

/-- The selected declaration must belong to the verified IEEE package. -/
def owns (library : Library) (id : DeclId) : Bool :=
  library.mathRealScope.any fun scope => library.names.declarations[id.index]?.any (·.scope == scope)

/-- The value and optional assertion returned by one pure function call. -/
structure Outcome where
  /-- Finite real result, including the specified fallback on a domain error. -/
  value : Rat
  /-- Assertion text from the embedded function body, if any. -/
  message : Option String := none

/-- The upper bound in this project's embedded STD.STANDARD. -/
private def high : Rat := Rat.ofInt (179769313486232 * 10 ^ 294)

/-- MATH_PI rounded once, just as at the package declaration. -/
private def pi : Rat := 884279719003555 / 281474976710656

/-- Round before converting. The significand fits into an exactly
representable unsigned integer even for subnormals. -/
private def binary (x : Rat) : Except String Float := do
  if x == high || x == -high then
    let largest := Float.ofBits 0x7fefffffffffffff
    return if x < 0 then -largest else largest
  let v ← Floating.realValue x
  if v == 0 then return 0
  let m := if v < 0 then -v else v
  let e := max (-1022) (Floating.log2 m) - 52
  let n := (m / Fixed.weight e).num.natAbs
  let f := (UInt64.ofNat n).toFloat.scaleB e
  return if v < 0 then -f else f

/-- Decode the IEEE fields without a decimal string round trip. -/
private def exact (f : Float) : Except String Rat := do
  unless f.isFinite do throw "elementary function result outside REAL range"
  let bits := f.toBits.toNat
  let e := (bits >>> 52) % 2048
  let m : Nat := bits % 2^52 + if e == 0 then 0 else 2^52
  let v := Rat.ofInt m * Fixed.weight (Int.ofNat (max e 1) - 1075)
  return if f < 0 then -v else v

/-- Construct an assertion with a defined continuation value. -/
private def domain (text : String) (value : Rat := 0) : Outcome :=
  {value, message := some text}

/-- Respect the package's exact values at the four quadrants, including
the signs of the fallback results at the two tangent poles. -/
private def circular (op : String) (x : Rat) : Except String Outcome := do
  let a := if x < 0 then -x else x
  let quadrants := a * 2 / pi
  let f ← binary a
  if quadrants.den == 1 then
    let n := quadrants.num
    let q := n % 4
    let s : Rat := if x < 0 then -1 else 1
    if op == "cos" then return {value := if q == 0 then 1 else if q == 2 then -1 else 0}
    if q % 2 == 0 then return {value := 0}
    let sign := if q == 1 then s else -s
    if op == "sin" then return {value := sign}
    let pole := if q == 1 then "MATH_PI_OVER_2" else "MATH_3_PI_OVER_2"
    return domain s!"X is a multiple of {pole} in TAN(X)" (sign * high)
  let angle := if x < 0 then -f else f
  return {value := ← exact (if op == "sin" then angle.sin else if op == "cos" then angle.cos else angle.tan)}

/-- Evaluate one argument, checking the IEEE domains before entering
the elementary functions of Lean's Float library. -/
private def unary (op : String) (x : Rat) : Except String Outcome := do
  match op with
  | "sign" => return {value := if x < 0 then -1 else if x == 0 then 0 else 1}
  | "floor" => return {value := Rat.ofInt x.floor}
  | "ceil" => return {value := Rat.ofInt x.ceil}
  | "round" => return {value := Rat.ofInt (nearestInteger x)}
  | "trunc" => return {value := Rat.ofInt (if x < 0 then x.ceil else x.floor)}
  | "sin" | "cos" | "tan" => return ← circular op x
  | _ => pure ()
  let f ← binary x
  let result ← match op with
    | "sqrt" =>
      if x < 0 then return domain "X < 0.0 in SQRT(X)"
      pure f.sqrt
    | "cbrt" => pure f.cbrt
    | "exp" =>
      -- The package declaration defines the valid domain explicitly.
      -- Section 16.6(f) specifies ERROR for an invalid argument.
      let limit := (Float.ofBits 0x7fefffffffffffff).log
      if f > limit then return domain "X > LOG(REAL'HIGH) in EXP(X)" high
      pure (if f ≤ -limit then 0 else f.exp)
    | "log" | "log2" | "log10" =>
      if x ≤ 0 then return domain s!"X <= 0.0 in {op.toUpper}(X)" (-high)
      pure (if op == "log" then f.log else if op == "log2" then f.log2 else f.log10)
    | "arcsin" | "arccos" | "arctanh" =>
      if op == "arctanh" then
        if f.abs ≥ 1 then return domain "ABS(X) >= 1.0 in ARCTANH(X)" x
        pure f.atanh
      else
        if x < -1 || x > 1 then return domain s!"ABS(X) > 1.0 in {op.toUpper}(X)" x
        if op == "arcsin" && f.abs == 1 then return {value := if x < 0 then -pi/2 else pi/2}
        if op == "arccos" && f == -1 then return {value := pi}
        if op == "arccos" && f == 0 then return {value := pi/2}
        pure (if op == "arcsin" then f.asin else f.acos)
    | "arctan" => pure f.atan
    | "sinh" => pure f.sinh
    | "cosh" => pure f.cosh
    | "tanh" => pure f.tanh
    | "arcsinh" => pure f.asinh
    | "arccosh" =>
      if x < 1 then return domain "X < 1.0 in ARCCOSH(X)" x
      pure f.acosh
    | _ => throw s!"unknown MATH_REAL function {op}"
  return {value := ← exact result}

/-- The two-argument arctangent takes Y first. Power distinguishes the
integer and real overloads when reporting an invalid base. -/
private def pair (op : String) (integerBase : Bool) (x y : Rat) : Except String Outcome := do
  match op with
  | "realmin" => return {value := min x y}
  | "realmax" => return {value := max x y}
  | "mod" =>
    if y == 0 then return domain "MOD(X, 0.0) is undefined"
    return {value := x - y * Rat.ofInt (x / y).floor}
  | "**" =>
    let zero := if integerBase then "0" else "0.0"
    if x < 0 && y != 0 then return domain s!"X < {zero} and Y /= 0.0 in X**Y"
    if x == 0 && y ≤ 0 then return domain s!"X = {zero} and Y <= 0.0 in X**Y"
    if y == 0 then return {value := 1}
    if y == 1 then return {value := x}
    return {value := ← exact ((← binary x).pow (← binary y))}
  | "log" =>
    if x ≤ 0 then return domain "X <= 0.0 in LOG(X, BASE)" (-high)
    if y ≤ 0 || y == 1 then return domain "BASE <= 0.0 or BASE = 1.0 in LOG(X, BASE)" (-high)
    return {value := ← exact ((← binary x).log / (← binary y).log)}
  | "arctan" =>
    if x == 0 && y == 0 then return domain "ARCTAN(0.0, 0.0) is undetermined"
    if x == 0 then return {value := if y < 0 then pi else 0}
    if y == 0 then return {value := if x < 0 then -pi/2 else pi/2}
    return {value := ← exact (Float.atan2 (← binary x) (← binary y))}
  | _ => throw s!"unknown binary MATH_REAL function {op}"

/-- Apply the selected profile to actuals already placed in formal order. -/
def evaluate (op : String) (first : TypeId) (values : List Value) : Except String Outcome :=
  match values with
  | [.number x] => unary op x
  | [.number x, .number y] => pair op.toLower (first == Builtin.integer || first == Builtin.universalInteger) x y
  | _ => .error s!"invalid arguments to MATH_REAL.{op}"

end LeanVHDL.ResolvedCore.Semantic.MathReal
