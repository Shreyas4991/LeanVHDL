/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import Init.Data.Rat

/-!
# VHDL time units and simulation durations

`TimeUnit` represents the eight physical units of `STD.STANDARD.TIME`.
`TimeUnit.convert` converts signed quantities exactly using rational arithmetic.
`Duration` represents a nonnegative simulation interval at femtosecond resolution.

For example, `Duration.of 5 .ns` and `Duration.of 5000 .ps` denote the same
interval. Use `Duration.ofRat?` for fractional input and `Duration.inUnit` to
recover an exact quantity in any unit.
-/

namespace LeanVHDL

/-- Physical units in the VHDL declaration of TIME, from smallest to largest. -/
inductive TimeUnit where
  /-- Femtosecond, the simulator's smallest time step. -/
  | fs
  /-- Picosecond, one thousand femtoseconds. -/
  | ps
  /-- Nanosecond, one thousand picoseconds. -/
  | ns
  /-- Microsecond, one thousand nanoseconds. -/
  | us
  /-- Millisecond, one thousand microseconds. -/
  | ms
  /-- Second, one thousand milliseconds. -/
  | sec
  /-- Minute, sixty seconds. -/
  | min
  /-- Hour, sixty minutes. -/
  | hr
  deriving BEq, DecidableEq, Repr, Inhabited

namespace TimeUnit

/-- All standard units in declaration order. -/
def all : List TimeUnit := [.fs, .ps, .ns, .us, .ms, .sec, .min, .hr]

/-- Canonical VHDL spelling, shared by source declarations and waveform labels. -/
def symbol : TimeUnit → String
  | .fs => "fs"
  | .ps => "ps"
  | .ns => "ns"
  | .us => "us"
  | .ms => "ms"
  | .sec => "sec"
  | .min => "min"
  | .hr => "hr"

instance : ToString TimeUnit := ⟨symbol⟩

/-- Resolve a VHDL basic identifier without regard to case. -/
def parse? (name : String) : Option TimeUnit :=
  let key := name.toLower
  all.find? (·.symbol == key)

/-- Number of femtoseconds per unit. These factors also define the predefined
physical unit values used by VHDL name resolution and semantic analysis. -/
def scaleFs : TimeUnit → Nat
  | .fs => 1
  | .ps => 10 ^ 3
  | .ns => 10 ^ 6
  | .us => 10 ^ 9
  | .ms => 10 ^ 12
  | .sec => 10 ^ 15
  | .min => 60 * 10 ^ 15
  | .hr => 3600 * 10 ^ 15

/-- Convert a signed quantity between units without rounding.
For example, `TimeUnit.convert 1 .sec .min` is exactly `1 / 60`. -/
def convert (amount : Rat) (source target : TimeUnit) : Rat :=
  amount * source.scaleFs / target.scaleFs

/-- Largest unit in which an interval has an integral value. Zero carries no
scale information, so a zero-only timeline uses femtoseconds by default. -/
def largestExact (fs : Nat) : TimeUnit :=
  if fs == 0 then .fs else (all.reverse.find? (fun u => fs % u.scaleFs == 0)).getD .fs

/-- Extract decimal TIME digits while the current place is an integral
number of femtoseconds. For minutes and hours this avoids emitting a
fraction such as `61/60`, which TEXTIO.READ cannot parse as a time. -/
def formatTime (fs : Int) (unit : TimeUnit) : String := Id.run do
  let mut scale := unit.scaleFs
  let mut rest := fs.natAbs % scale
  let mut text := (if fs < 0 then "-" else "") ++ toString (fs.natAbs / scale)
  if rest != 0 then
    text := text.push '.'
    for _ in [: (toString scale).length] do
      if rest == 0 || scale % 10 != 0 then break
      scale := scale / 10
      text := text ++ toString (rest / scale)
      rest := rest % scale
  return text ++ " " ++ unit.symbol

end TimeUnit

/-- A nonnegative elapsed time or delay, stored independently of its display unit. -/
structure Duration where
  /-- Exact number of femtoseconds. There is no floating-point rounding. -/
  timeFs : Nat
  deriving BEq, DecidableEq, Repr, Inhabited, Ord

namespace Duration

/-- Construct an interval from a whole number of the given unit. -/
def of (amount : Nat) (unit : TimeUnit) : Duration :=
  ⟨amount * unit.scaleFs⟩

/-- Convert a fractional amount to a simulation interval. Negative values and
fractions of a femtosecond are rejected instead of being silently rounded. -/
def ofRat? (amount : Rat) (unit : TimeUnit) : Option Duration := do
  let fs := TimeUnit.convert amount unit .fs
  guard (fs.num ≥ 0 && fs.den == 1)
  return ⟨fs.num.toNat⟩

/-- Read a decimal duration such as `12.5ns` or `12.5 ns`. Require an explicit
VHDL unit and a whole number of femtoseconds. No floating-point conversion
or silent rounding occurs, even for large durations. -/
def parse? (text : String) : Option Duration := do
  let input := text.trimAscii
  let digits := (input.takeWhile fun c => c.isDigit || c == '.').toString
  let suffix := (input.drop digits.length).trimAscii
  let unit ← TimeUnit.parse? suffix.toString
  match digits.splitOn "." with
  | [whole] => return of (← whole.toNat?) unit
  | [whole, fraction] =>
    let n ← whole.toNat?
    let part ← fraction.toNat?
    ofRat? ((n : Rat) + (part : Rat) / 10 ^ fraction.length) unit
  | _ => none

/-- Express an interval in the requested unit, preserving fractional parts. -/
def inUnit (duration : Duration) (unit : TimeUnit) : Rat :=
  TimeUnit.convert duration.timeFs .fs unit

instance : OfNat Duration 0 := ⟨⟨0⟩⟩

instance : Add Duration := ⟨fun a b => ⟨a.timeFs + b.timeFs⟩⟩

/-- Print an exact decimal when possible, or a reduced fraction for repeating
values such as one second expressed in minutes. Among the standard scales
the largest exponent of 2 or 5 is 19 (in one hour), so any terminating
decimal requires at most 19 fractional digits. -/
def format (duration : Duration) (unit : TimeUnit) : String := Id.run do
  let scale := unit.scaleFs
  let whole := duration.timeFs / scale
  let mut remainder := duration.timeFs % scale
  if remainder == 0 then return s!"{whole} {unit}"
  let mut digits := ""
  for _ in [:19] do
    digits := digits ++ toString (10 * remainder / scale)
    remainder := 10 * remainder % scale
    if remainder == 0 then return s!"{whole}.{digits} {unit}"
  let ratio := duration.inUnit unit
  return s!"{ratio.num}/{ratio.den} {unit}"

end Duration

end LeanVHDL
