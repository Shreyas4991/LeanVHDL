/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Time
import Std.Data.HashMap

/-!
# Settled signal histories from GHDL

The timed comparison suite reads GHDL's line-oriented VCD output for logic,
vectors and nonnegative integers. Each signal is identified by its full
instance path. Histories retain the settled initial value and changes at
physical times in femtoseconds. Delta order is tested on native traces.
-/

namespace LeanVHDLTest.Differential.Vcd

open LeanVHDL

/-- A chronological sequence of physical times in femtoseconds and logic words. -/
abbrev History := List (Nat × String)

/-- One settled history per hierarchical signal name. -/
abbrev Dump := Std.HashMap String History

/-- Take the final sample at each time before dropping unchanged values.
A pulse that returns to the previous level within one time slot disappears. -/
def settle (samples : History) : History :=
  let latest := samples.foldl (init := []) fun acc sample =>
    match acc with
    | last :: earlier => if last.1 == sample.1 then sample :: earlier else sample :: acc
    | [] => [sample]
  let distinct := latest.reverse.foldl (init := []) fun acc sample =>
    if acc.head?.map Prod.snd == some sample.2 then acc else sample :: acc
  distinct.reverse

/-- GHDL emits the declared width for vectors and minimal binary words for integers. -/
private structure Channel where
  /-- Signal name including all enclosing scopes, without the VCD range suffix. -/
  path : String
  /-- Declared bit width. -/
  width : Nat
  /-- Integers may omit leading zeroes. -/
  numeric : Bool

/-- Split the space-separated fields written by GHDL. -/
private def fields (line : String) : List String :=
  (line.splitOn " ").filter (!·.isEmpty)

/-- Read the time unit and map VCD codes to signal paths. Unsupported declarations
are errors so a signal cannot silently disappear from the comparison. -/
private def header (text : String) : Except String (Nat × Std.HashMap String Channel) := do
  let mut scopes := []
  let mut channels := {}
  let mut scale := none
  let mut expectScale := false
  for line in text.splitOn "\n" do
    let words := fields line.trimAscii.toString
    if expectScale then
      let [amount, symbol] := words | throw "malformed VCD timescale"
      let some n := amount.toNat? | throw "invalid VCD timescale"
      let some unit := TimeUnit.parse? symbol | throw s!"unknown VCD unit {symbol}"
      if n == 0 then throw "zero VCD timescale"
      scale := some (n * unit.scaleFs)
      expectScale := false
      continue
    match words with
    | ["$timescale"] =>
      if scale.isSome then throw "duplicate VCD timescale"
      expectScale := true
    | ["$scope", _, name, "$end"] => scopes := name :: scopes
    | ["$upscope", "$end"] =>
      let _ :: outer := scopes | throw "unmatched VCD upscope"
      scopes := outer
    | ["$var", kind, size, code, name, "$end"] =>
      unless kind == "reg" || kind == "integer" do throw s!"unsupported VCD type {kind}"
      let some width := size.toNat? | throw s!"bad VCD width for {name}"
      let base := (name.splitOn "[").headD ""
      let path := String.intercalate "." (base :: scopes).reverse
      if width == 0 || channels.contains code then throw s!"invalid VCD declaration for {path}"
      channels := channels.insert code {path, width, numeric := kind == "integer"}
    | "$var" :: _ | "$scope" :: _ | "$upscope" :: _ => throw s!"malformed VCD header {line}"
    | _ => pure ()
  let some unit := scale | throw "missing VCD timescale"
  unless scopes.isEmpty && !channels.isEmpty do throw "incomplete VCD header"
  return (unit, channels)

/-- Decode the single-character and binary word records used in the fixtures. -/
private def change (line : String) : Except String (String × String) := do
  if line.startsWith "b" then
    let [word, code] := fields line | throw s!"invalid VCD change {line}"
    return (code, (word.drop 1).toString)
  return ((line.drop 1).toString, (line.take 1).toString)

/-- Decode a complete fixture dump. Reject missing initial values, duplicate paths,
out-of-order times, unknown codes and changes inconsistent with declared widths. -/
def parse (text : String) : Except String Dump := do
  let [declarations, body] := text.splitOn "$enddefinitions $end"
    | throw "missing or repeated end of VCD definitions"
  let (scale, channels) ← header declarations
  let mut now := none
  let mut changes : Dump := {}
  for raw in body.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    if line.startsWith "#" then
      let some ticks := (line.drop 1).toString.toNat? | throw s!"invalid VCD time {line}"
      let time := ticks * scale
      if time < now.getD 0 then throw s!"VCD time moved backwards at {line}"
      now := some time
      continue
    let some time := now | throw "VCD change before first timestamp"
    let (code, value) ← change line
    let some channel := channels[code]? | throw s!"undeclared VCD code {code}"
    let alphabet := if channel.numeric then "01" else "UX01ZWLH-"
    unless !value.isEmpty && value.toList.all (fun c => alphabet.contains c) &&
        (value.length == channel.width || (channel.numeric && value.length < channel.width)) do
      throw s!"invalid VCD value {value} for {channel.path} at {time} fs"
    changes := changes.insert code ((time, value) :: changes.getD code [])
  let mut result : Dump := {}
  for (code, channel) in channels do
    let samples := (changes.getD code []).reverse
    unless samples.head?.map Prod.fst == some 0 do
      throw s!"missing initial VCD sample for {channel.path}"
    if result.contains channel.path then throw s!"ambiguous VCD path {channel.path}"
    result := result.insert channel.path (settle samples)
  return result

end LeanVHDLTest.Differential.Vcd
