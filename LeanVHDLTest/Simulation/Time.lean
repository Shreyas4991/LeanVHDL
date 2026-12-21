/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Time

/-!
# Physical time conversion tests

These checks cover the VHDL unit names and their relative scales, exact
rational conversions, and the femtosecond boundary for simulation durations.
-/

namespace LeanVHDLTest.TimeTests

open LeanVHDL

/-- Fail the suite if a conversion changes the physical duration. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Exercise all ordered unit pairs, including nonterminating decimal ratios. -/
def run : IO Unit := do
  ensure (Duration.parse? "12.5ns" == some (.of 12500 .ps) &&
    Duration.parse? " 0.001 PS " == some (.of 1 .fs) &&
    Duration.parse? "9007199254740993fs" == some ⟨9007199254740993⟩)
    "duration text lost precision"
  for invalid in ["", "-1ns", "ns", "1.2.3ns", ".5ns", "1.ns", "5", "1.1fs", "1ms!"] do
    ensure (Duration.parse? invalid).isNone s!"invalid duration accepted: {invalid}"
  let units := TimeUnit.all
  ensure (units.map TimeUnit.symbol == ["fs", "ps", "ns", "us", "ms", "sec", "min", "hr"])
    "wrong standard time units"
  ensure (TimeUnit.fs.scaleFs == 1 && (TimeUnit.parse? "minute").isNone)
    "wrong base scale or accepted an unknown unit"
  for a in units, b in units.drop 1, factor in [1000, 1000, 1000, 1000, 1000, 60, 60] do
    ensure (Duration.of factor a == Duration.of 1 b) s!"incorrect conversion between {a} and {b}"
  for unit in units do
    ensure (TimeUnit.parse? unit.symbol.toUpper == some unit) s!"cannot parse {unit}"
    for target in units do
      let quantity : Rat := -7 / 3
      let converted := TimeUnit.convert quantity unit target
      ensure (TimeUnit.convert converted target unit == quantity)
        s!"inexact round trip between {unit} and {target}"
      let duration := Duration.of 123 unit
      ensure (Duration.ofRat? (duration.inUnit target) target == some duration)
        s!"duration lost precision in {target}"
  ensure (Duration.ofRat? (5 / 2) .ns == some (Duration.of 2500 .ps))
    "fractional nanoseconds lost precision"
  ensure ((Duration.ofRat? (-1) .fs).isNone && (Duration.ofRat? (1 / 10) .fs).isNone)
    "invalid simulation duration was rounded"
  let mixed := Duration.of 1 .hr + Duration.of 1 .fs
  ensure (mixed.format .sec == "3600.000000000000001 sec") "large duration lost one femtosecond"
  ensure ((Duration.of 6866455078125 .fs).format .hr == "0.0000019073486328125 hr")
    "terminating decimal was displayed as a fraction"
  ensure ((Duration.of 1 .sec).format .min == "1/60 min") "repeating decimal was rounded"
  ensure ((Duration.of 0 .fs).format .ns == "0 ns") "zero ignored the requested display unit"
  IO.println "Time tests passed for all eight VHDL units and exact duration conversions."

end LeanVHDLTest.TimeTests
