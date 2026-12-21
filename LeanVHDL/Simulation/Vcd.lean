/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Channels

/-!
# Value change dumps for external waveform viewers

The VCD writer projects a native trace onto physical time. Each timestamp
contains the last effective value of every changed signal, including updates
during initialization. Intermediate deltas and VHDL logic strengths remain
available in the original trace and its JSON representation.
-/

namespace LeanVHDL.Simulation

open ResolvedCore.Semantic

namespace Vcd

/-- The declaration and all updates for a channel must use the same encoding. -/
private inductive Encoding where
  /-- A single four-state logic value. -/
  | logic
  /-- A vector in declared left-to-right order, including its original indices. -/
  | vector (range : VectorRange)
  /-- Unsigned enumeration position, sized to fit every literal. -/
  | ordinal (width : Nat)
  /-- Signed two's complement integer or time in femtoseconds. -/
  | signed (width : Nat)
  deriving Inhabited

/-- Select the representation from the elaborated type, independently of
the values observed during this particular run. -/
private def encoding (signal : Signal) : Except String Encoding := do
  let type := signal.type.template
  if type == Builtin.bitVector || Builtin.logicArray type then
    let some r := signal.vectorRange | throw s!"{signal.path}: missing vector range"
    if r.width == 0 then throw s!"{signal.path}: VCD cannot represent an empty vector"
    return .vector r
  if type == Builtin.bit || type == Builtin.logic || type == Builtin.boolean then
    return .logic
  if !signal.literals.isEmpty then return .ordinal ((signal.literals.size - 1).log2 + 1)
  if type == Builtin.integer then return .signed 32
  if type == Builtin.time then return .signed 64
  throw s!"{signal.path}: unsupported VCD numeric type, use JSON for exact values"

/-- VCD tokens cannot contain whitespace. Encode whole extended names and
generated labels injectively with a prefix unavailable to basic VHDL names. -/
private def identifier (name : String) : String :=
  if name.toList.head?.any Char.isAlpha &&
      name.toList.all (fun c => c.isAlphanum || "_.,()-".toList.contains c)
  then name
  else "_v_" ++ String.intercalate "_" (name.toList.map (toString ·.toNat))

/-- Use object IDs as stable codes, even when non-signal objects intervene. -/
private def declaration (signal : Signal) (kind : Encoding) : String :=
  let (keyword, width, suffix) := match kind with
    | .logic => ("reg", 1, "")
    | .vector r => ("reg", r.width, s!"[{r.left}:{r.right}]")
    | .ordinal n => ("reg", n, "")
    | .signed n => ("integer", n, "")
  let name := identifier signal.name
  s!"$var {keyword} {width} s{signal.object.index} {name}{suffix} $end\n"

/-- Group declarations by instance. A dot inside an extended identifier
belongs to that identifier and never creates another hierarchy level. -/
private def header (signals : Array Signal) (kinds : Array Encoding) : Except String String := do
  let mut out := "$version LeanVHDL $end\n$timescale\n  1 fs\n$end\n"
  let mut scope : Array String := #[]
  let mut names : Std.HashSet String := {}
  let paths := signals.map fun s => String.intercalate "." (s.hierarchy.toList.map identifier)
  let order := (Array.range signals.size).qsort fun i j =>
    if paths[i]! == paths[j]! then i < j else paths[i]! < paths[j]!
  for i in order do
    let signal := signals[i]!
    let mut shared := 0
    for a in scope, b in signal.hierarchy do
      if a != b then break
      shared := shared + 1
    if shared != scope.size || shared != signal.hierarchy.size then names := {}
    if names.contains signal.name then throw s!"duplicate VCD signal {signal.path}"
    names := names.insert signal.name
    for _ in [shared:scope.size] do out := out ++ "$upscope $end\n"
    scope := signal.hierarchy
    for j in [shared:scope.size] do
      out := out ++ s!"$scope module {identifier scope[j]!} $end\n"
    out := out ++ declaration signal kinds[i]!
  for _ in scope do out := out ++ "$upscope $end\n"
  return out ++ "$enddefinitions $end\n"

/-- Collapse strengths only at the VCD boundary. Floating lines retain Z. -/
private def logic (signal : Signal) (value : Value) : Except String Char := do
  let .enumeration i := value | throw s!"{signal.path}: expected a logic literal"
  match signal.literals[i]? with
  | some "0" | some "L" | some "false" => return '0'
  | some "1" | some "H" | some "true" => return '1'
  | some "Z" => return 'Z'
  | some "U" | some "X" | some "W" | some "-" => return 'X'
  | _ => throw s!"{signal.path}: invalid logic literal at position {i}"

/-- Emit exactly the declared number of bits, including leading zeroes. -/
private def binary (width n : Nat) : String :=
  let digits := Nat.toDigits 2 n
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

/-- Check dimensions and signed bounds before encoding a settled sample. -/
private def word (signal : Signal) (kind : Encoding) (value : Value) : Except String String := do
  match kind, value with
  | .logic, _ => return String.singleton (← logic signal value)
  | .vector r, .array elements =>
    unless elements.length == r.width do throw s!"{signal.path}: wrong vector width"
    return String.ofList (← elements.mapM (logic signal))
  | .ordinal width, .enumeration i =>
    unless i < signal.literals.size do throw s!"{signal.path}: invalid enumeration position"
    return binary width i
  | .signed width, .number n =>
    let limit : Int := 2 ^ (width - 1)
    unless n.den == 1 && -limit ≤ n.num && n.num < limit do
      throw s!"{signal.path}: {n} does not fit a signed {width}-bit VCD integer"
    return binary width (n.num % (2 * limit)).toNat
  | _, _ => throw s!"{signal.path}: value does not match the VCD declaration"

/-- Walk the two chronological arrays once. Stage only the latest value of
each dirty signal until the last delta, then compare the four-state words.
Keep the final observation even if no signal changed at that time. -/
def render (trace : Trace) : Except String String := do
  let trace ← trace.waveforms
  if trace.signals.isEmpty then throw "VCD requires at least one signal"
  unless trace.instants[0]? == some ⟨0, 0⟩ do throw "missing VCD initialization instant"
  let kinds ← trace.signals.mapM encoding
  let mut out ← header trace.signals kinds
  let mut indices : Std.HashMap Nat Nat := {}
  let mut pending : Std.TreeMap Nat Value := {}
  let mut previous := Array.replicate trace.signals.size ""
  for signal in trace.signals, i in [:trace.signals.size] do
    if indices.contains signal.object.index then throw s!"duplicate VCD object {signal.path}"
    indices := indices.insert signal.object.index i
    pending := pending.insert i signal.initial
  let mut cursor := 0
  for instant in trace.instants, j in [:trace.instants.size] do
    while let some event := trace.events[cursor]? do
      if event.timeFs != instant.timeFs || event.delta != instant.delta then break
      let some i := indices[event.object.index]? | throw "unknown object in VCD event"
      pending := pending.insert i event.value
      cursor := cursor + 1
    if let some next := trace.instants[j + 1]? then
      if next.timeFs < instant.timeFs then throw "VCD time moved backwards"
      if next.timeFs == instant.timeFs then
        if next.delta ≤ instant.delta then throw "unordered VCD deltas"
        continue
    let mut changes := ""
    for (i, value) in pending do
      let signal := trace.signals[i]!
      let bits ← word signal kinds[i]! value
      if bits == previous[i]! then continue
      previous := previous.set! i bits
      let payload := match kinds[i]! with
        | .logic => bits
        | _ => "b" ++ bits ++ " "
      changes := changes ++ s!"{payload}s{signal.object.index}\n"
    pending := {}
    if !changes.isEmpty || instant.timeFs == trace.timeFs then
      out := out ++ s!"#{instant.timeFs}\n" ++ changes
  unless cursor == trace.events.size do throw "VCD event has no matching instant in trace order"
  return out

end Vcd

/-- Render a settled four-state VCD with one-femtosecond resolution.
Use `Trace.toJson` to preserve delta cycles and all nine logic literals. -/
def Trace.toVcd (trace : Trace) : Except String String :=
  Vcd.render trace

/-- Validate and render the complete dump before opening the destination file. -/
def Trace.writeVcd (trace : Trace) (path : System.FilePath) : IO Unit := do
  IO.FS.writeFile path (← IO.ofExcept trace.toVcd)

end LeanVHDL.Simulation
