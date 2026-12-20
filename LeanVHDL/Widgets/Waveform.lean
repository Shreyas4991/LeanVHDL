/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.Evaluate
import ProofWidgets.Component.Basic

/-!
# Signal waveforms in the Lean Infoview

`#trace_vhdl` simulates an embedded design and displays the effective values of
its signals. A shared, sparse representation supplies both the interactive
ProofWidgets timeline and the text table printed by Lean in a terminal.
Moving the cursor or switching time units never reruns the simulation.
-/

namespace LeanVHDL.Widgets

open Simulation

/-- A labelled position on the timeline. -/
structure Tick where
  /-- Decimal femtoseconds as a string to preserve integers beyond JavaScript's safe range. -/
  timeFs : String
  /-- Delta index within this physical time, retained when the display unit changes. -/
  delta : Nat
  /-- Human-readable physical time or expanded delta label in the initial unit. -/
  label : String
  deriving Lean.ToJson, Lean.FromJson, Inhabited

/-- A new value starting at a particular tick, held until the next sample. -/
structure Sample where
  /-- Index in the waveform's displayed tick array. -/
  tick : Nat
  /-- Value as a VHDL literal or a number. -/
  value : String
  deriving Lean.ToJson, Lean.FromJson

/-- One scalar signal on the timeline. -/
structure Row where
  /-- Full instance path, including the signal name. -/
  path : String
  /-- Draw a two-level waveform for the literals 0 and 1. -/
  binary : Bool
  /-- Initial sample followed by effective changes in delta order. -/
  samples : Array Sample
  deriving Lean.ToJson, Lean.FromJson

/-- Display data shared by the Infoview and terminal renderers. -/
structure Waveform where
  /-- Ordered physical times or individual delta cycles. -/
  ticks : Array Tick
  /-- True when individual delta cycles occupy equal-width columns. -/
  expanded : Bool
  /-- VHDL symbols and their exact femtosecond scales, encoded as decimal strings. -/
  units : List (String × String) :=
    TimeUnit.all.map fun u => (u.symbol, toString u.scaleFs)
  /-- Largest common unit that keeps every tick integral. -/
  autoUnit : String
  /-- Initial display choice, or "auto" for the common unit. -/
  unit : String
  /-- Axis description shared by the widget and terminal. -/
  axis : String
  /-- Whether the simulation settled or reached a requested time. -/
  status : String
  /-- Selected signals in elaboration order. -/
  rows : Array Row
  deriving Lean.ToJson, Lean.FromJson

/-- Interpret an enumeration position in the signal's declared type. -/
private def label (signal : Signal) : ResolvedCore.Semantic.Value → String
  | .enumeration i => signal.literals[i]?.getD "?"
  | .number n => toString n
  | _ => "?"

/-- Use one scale for the entire timeline. Zero does not affect the greatest
common divisor, so an initial zero inherits the scale of the later ticks. -/
private def commonUnit (trace : Trace) : TimeUnit :=
  TimeUnit.largestExact (trace.instants.foldl (fun g t => Nat.gcd g t.timeFs) 0)

/-- Collect sparse changes in a single pass. A local name must be unique
across the hierarchy. A full instance path disambiguates repeated names. -/
def Waveform.ofTrace (result : Trace) (name : Option String := none)
    (deltas : Option Bool := none) (unit : Option TimeUnit := none) :
    Except String Waveform := do
  let expanded := deltas.getD (result.timeFs == 0)
  let automatic := commonUnit result
  let display := unit.getD automatic
  let axis := if !expanded then "Time" else if result.timeFs == 0 then s!"0 {display}"
    else "Time · Δ"
  let status := match result.completion with
    | .active => "Active"
    | .quiescent => "Quiescent"
    | .timeLimit => "Time limit"
  let mut ticks : Array Tick := #[]
  let mut positions : Std.HashMap (Nat × Nat) Nat := {}
  for instant in result.instants do
    if expanded || instant.delta == 0 then
      let time := instant.time.format display
      let label := if !expanded then time else if result.timeFs == 0 then s!"Δ{instant.delta}"
        else s!"{time} Δ{instant.delta}"
      ticks := ticks.push {timeFs := toString instant.timeFs, delta := instant.delta, label}
    positions := positions.insert (instant.timeFs, instant.delta) (ticks.size - 1)
  let signals ← match name with
    | none => pure result.signals
    | some path => do
      let some signal := result.signal? path
        | throw s!"unknown or ambiguous signal '{path}', use a full instance path"
      pure #[signal]
  let mut indices : Std.TreeMap Nat Nat := {}
  let mut rows : Array Row := #[]
  for signal in signals do
    indices := indices.insert signal.object.index rows.size
    rows := rows.push {
      path := signal.path
      binary := signal.literals == #["0", "1"]
      samples := #[{tick := 0, value := label signal signal.initial}] }
  for event in result.events do
    if let some i := indices.get? event.object.index then
      let some tick := positions.get? (event.timeFs, event.delta)
        | throw "signal event has no corresponding simulation instant"
      let sample : Sample := {tick, value := label signals[i]! event.value}
      rows := rows.modify i fun row =>
        let prior := if row.samples.back?.any (·.tick == tick) then row.samples.pop else row.samples
        {row with samples := prior.push sample}
  return {
    ticks, expanded, axis, status, rows
    autoUnit := automatic.symbol
    unit := (unit.map TimeUnit.symbol).getD "auto" }

/-- Show the first and last cycles of long runs without expanding the whole trace. -/
def Waveform.toText (wave : Waveform) : String := Id.run do
  if wave.rows.isEmpty then return s!"{wave.ticks.back!.label}  (no signals)"
  let count := wave.ticks.size
  let shown := if count ≤ 12 then List.range count
    else List.range 6 ++ List.range' (count - 6) 6
  let lines := (wave.axis :: shown.map (fun i => wave.ticks[i]!.label)) ::
    wave.rows.toList.map fun row =>
    row.path :: shown.map fun d =>
      (row.samples.findRev? (·.tick ≤ d)).map (·.value) |>.getD "?"
  let widths := lines.transpose.map fun col => (col.map String.length).foldl max 0
  return String.intercalate "\n" <| lines.map fun line => Id.run do
    let mut cells := #[]
    for cell in line, width in widths, i in [:line.length] do
      if count > 12 && i == 7 then cells := cells.push "…"
      let pad := String.ofList (List.replicate (width - cell.length) ' ')
      cells := cells.push (if i == 0 then cell ++ pad else pad ++ cell)
    return String.intercalate "  " cells.toList

/-- A time cursor shared by the signal values, binary step plots and labelled scalar rows. -/
@[widget_module]
def waveform : ProofWidgets.Component Waveform where
  javascript := r###"
import * as React from 'react'
const h = React.createElement
// Keep arithmetic exact even when the absolute time is above 2^53 fs.
function formatTime(fs, scale, unit) {
  let remainder = fs % scale
  let text = String(fs / scale)
  if (remainder) text += '.'
  for (let i = 0; remainder && i < 19; i++) {
    text += String(10n * remainder / scale)
    remainder = 10n * remainder % scale
  }
  if (remainder) {
    let a = fs, b = scale
    while (b) [a, b] = [b, a % b]
    text = String(fs / a) + '/' + String(scale / a)
  }
  return text + ' ' + unit
}

export default function Waveform({rows, ticks, expanded, axis, status, units, autoUnit, unit}) {
  const last = ticks.length - 1
  const [choice, setChoice] = React.useState(unit)
  React.useEffect(() => setChoice(unit), [unit])
  const symbol = choice === 'auto' ? autoUnit : choice
  const scale = BigInt(units.find(([name]) => name === symbol)[1])
  const deltaOnly = expanded && ticks[last].timeFs === '0'
  const tickLabel = tick => {
    const time = formatTime(BigInt(tick.timeFs), scale, symbol)
    if (!expanded) return time
    return (deltaOnly ? '' : time + ' ') + 'Δ' + tick.delta
  }
  const [selected, select] = React.useState(last)
  const cursor = Math.min(selected, last)
  const count = Math.min(12, ticks.length)
  const start = Math.max(0, Math.min(cursor - 5, ticks.length - count))
  const visible = ticks.slice(start, start + count).map(t => ({...t, label: tickLabel(t)}))
  const offset = cursor - start
  const times = visible.map(t => BigInt(t.timeFs))
  const span = times[count - 1] - times[0]
  // In physical time, unequal intervals occupy proportionally different widths.
  // Expanded deltas instead get one column per update, even at the same time.
  const columns = expanded || span === 0n
  const x = i => columns ? i * 100 / count : 100 * Number(times[i] - times[0]) / Number(span)
  const center = i => columns ? x(i) + 50 / count : x(i)
  const accent = 'var(--vscode-textLink-foreground, #3186d9)'
  const line = 'var(--vscode-panel-border, #8885)'
  const mono = 'var(--vscode-editor-font-family, monospace)'
  const control = {color: 'inherit', font: 'inherit', background: 'transparent',
    border: '1px solid ' + line, borderRadius: 4, padding: '1px 8px', cursor: 'pointer'}
  const button = (step, text, title) => {
    const target = cursor + step
    const disabled = target < 0 || target > last
    return h('button', {type: 'button', title, 'aria-label': title, disabled,
      style: {...control, opacity: disabled ? 0.4 : 1}, onClick: () => select(target)}, text)
  }
  const header = h('div', {style: {display: 'flex', alignItems: 'center',
    gap: 8, padding: 8, flexWrap: 'wrap'}},
    h('strong', null, deltaOnly ? '0 ' + symbol + ' · Delta cycle' : axis),
    h('span', {style: {color: accent, fontFamily: mono}}, visible[offset].label),
    h('select', {'aria-label': 'Time unit', title: 'Time unit', value: choice,
      onChange: e => setChoice(e.target.value),
      style: {...control, background: 'var(--vscode-dropdown-background)',
        color: 'var(--vscode-dropdown-foreground)'}},
      h('option', {value: 'auto'}, 'Auto (' + autoUnit + ')'),
      units.map(([name]) => h('option', {key: name, value: name}, name))),
    h('input', {type: 'range', min: 0, max: last, value: cursor, 'aria-label': 'Simulation instant',
      'aria-valuetext': visible[offset].label,
      style: {accentColor: accent, flex: 1, minWidth: 36, width: 0},
      onChange: e => select(Number(e.target.value))}),
    button(-1, '‹', 'Previous instant'), button(1, '›', 'Next instant'))
  const cell = {padding: '0 9px', lineHeight: '38px', borderTop: '1px solid ' + line}
  const labelWidth = Math.max(...visible.map(t => t.label.length)) * 9 + 12
  const area = {...cell, padding: 0, position: 'relative',
    margin: columns ? 0 : '0 ' + labelWidth / 2 + 'px'}
  const tickStyle = {font: 'inherit', color: 'inherit', border: 0, position: 'absolute',
    background: 'transparent', padding: 0, cursor: 'pointer', height: 38}
  const minGap = 80 / Math.max(3, count)
  let previous = -Infinity
  const ruler = h('div', {style: area}, visible.map(({label}, i) => {
    const pos = center(i)
    if (!columns && i !== count - 1 && (pos - previous < minGap || 100 - pos < minGap)) return null
    previous = pos
    return h('button', {key: i, type: 'button', 'aria-pressed': offset === i, title: label,
      style: {...tickStyle, left: pos + '%', transform: 'translateX(-50%)',
        color: i === offset ? accent : 'inherit'}, onClick: () => select(start + i)}, label)
  }))
  function plot({path, binary, samples}) {
    const values = visible.map((_, i) => samples.findLast(s => s.tick <= start + i).value)
    const value = values[offset]
    const step = values.map((v, i) => (i ? 'H' + x(i) + 'V' : 'M0 ') +
      (v === '1' ? 8 : 30)).join(' ') + ' H100'
    const graph = h('svg', {width: '100%', height: 38, viewBox: '0 0 100 38',
      preserveAspectRatio: 'none', style: {position: 'absolute', inset: 0, overflow: 'visible'}},
      columns && h('rect', {x: x(offset), width: 100/count, height: 38,
        fill: accent, opacity: 0.12}),
      visible.map((_, i) => h('path', {key: i, d: 'M' + x(i) + ' 0v38',
        stroke: !columns && i === offset ? accent : line, vectorEffect: 'non-scaling-stroke'})),
      binary && h('path', {d: step, fill: 'none', stroke: accent, strokeWidth: 2,
        vectorEffect: 'non-scaling-stroke'}))
    return h(React.Fragment, {key: path},
      h('span', {style: cell}, path),
      h('strong', {style: {...cell, color: accent, textAlign: 'right'}}, value),
      h('div', {style: area}, graph, visible.map(({label}, i) => {
        const left = columns || i === 0 ? x(i) : (x(i - 1) + x(i)) / 2
        const right = i + 1 === count ? 100 : columns ? x(i + 1) : (x(i) + x(i + 1)) / 2
        return h('button', {key: i, type: 'button', title: path + ' · ' + label + ' = ' + values[i],
          'aria-label': path + ' at ' + label + ' is ' + values[i],
          onClick: () => select(start + i), style: {...tickStyle, left: left + '%',
            width: (right - left) + '%', overflow: 'hidden', textOverflow: 'ellipsis'}},
          binary ? null : values[i])
      })))
  }
  const width = Math.max(180, count * Math.max(42, labelWidth))
  return h('div', {style: {border: '1px solid ' + line, borderRadius: 6,
    whiteSpace: 'nowrap', fontSize: '0.95em', margin: '4px 0'}}, header,
    rows.length ? h('div', {style: {display: 'grid', fontFamily: mono, overflowX: 'auto',
      gridTemplateColumns: 'max-content max-content minmax(' + width + 'px, 1fr)'}},
      h('span', {style: cell}, 'Signal'), h('span', {style: cell}, 'Value'), ruler, rows.map(plot))
      : h('div', {style: cell}, 'No signals'),
    h('div', {style: {padding: '5px 9px', borderTop: '1px solid ' + line, opacity: 0.8}},
      status + ' · ' + tickLabel(ticks[last])))
}
"###

/-- Log one interactive message with a plain-text alternative for headless Lean. -/
def showTrace (result : Except String Trace) (name : Option String)
    (deltas : Option Bool) (unit : Option TimeUnit := none) : Lean.CoreM Unit := do
  let wave ← match result.bind (Waveform.ofTrace · name deltas unit) with
    | .ok wave => pure wave
    | .error message => throwError "{message}"
  let widget ← Lean.Widget.WidgetInstance.ofHash waveform.javascriptHash (pure (Lean.toJson wave))
  Lean.logInfo (.ofWidget widget (Lean.toMessageData wave.toText))

end LeanVHDL.Widgets

namespace LeanVHDL

/-- Named settings for the simulation and its display. Settings may appear in any order. -/
declare_syntax_cat vhdlTraceOption

syntax "(" &"top" " := " str ")" : vhdlTraceOption
syntax "(" &"until" " := " num ppSpace ident ")" : vhdlTraceOption
syntax "(" &"until" " := " scientific ppSpace ident ")" : vhdlTraceOption
syntax "(" &"unit" " := " ident ")" : vhdlTraceOption
syntax "(" &"deltas" " := " term ")" : vhdlTraceOption

/-- Validate a physical unit at the command site before elaborating the design. -/
private def traceUnit (id : Lean.Ident) : Lean.MacroM TimeUnit := do
  let some unit := TimeUnit.parse? id.getId.toString
    | Lean.Macro.throwErrorAt id "expected fs, ps, ns, us, ms, sec, min or hr"
  return unit

/-- Convert the numeric literal exactly. Reject a stop between simulation ticks. -/
private def traceStop (literal : Lean.Syntax) (id : Lean.Ident) : Lean.MacroM Duration := do
  let unit ← traceUnit id
  if let some n := literal.isNatLit? then return Duration.of n unit
  let some (mantissa, divide, exponent) := literal.isScientificLit?
    | Lean.Macro.throwErrorAt literal "expected a numeric duration"
  let factor : Rat := 10 ^ exponent
  let amount : Rat := if divide then mantissa / factor else mantissa * factor
  let some stop := Duration.ofRat? amount unit
    | Lean.Macro.throwErrorAt literal "stop time must be a whole number of femtoseconds"
  return stop

/--
`#trace_vhdl design (until := 100 ns)` displays a timed simulation in the
Infoview. The inclusive stop time accepts a whole or fractional duration in
fs, ps, ns, us, ms, sec, min or hr. Omit it to run until quiescence.

The display uses one unit across the timeline. Set it with `(unit := ps)` or
change it in the Infoview without rerunning the simulation. Auto selects the
largest unit that keeps all times integral. Timed runs show settled values
by default. Use `(deltas := true)` to inspect every update at a given time.
Zero-time designs display delta cycles by default.

Select one signal by local name or instance path, as in
`#trace_vhdl design "clk" (top := "bench") (until := 12.5 ns) (unit := ps)`.
In the terminal the same command prints a table. Use `LeanVHDL.trace` to
access the complete trace from a Lean program.
-/
syntax (name := traceVhdl) "#trace_vhdl " term:max (ppSpace str)?
  (ppSpace vhdlTraceOption)* : command

macro_rules
  | `(#trace_vhdl $source:term $[$signal:str]? $[$args:vhdlTraceOption]*) => do
    let mut selected ← `(none)
    let mut stop ← `(none)
    let mut expand ← `(none)
    let mut display ← `(none)
    let mut seen := []
    for arg in args do
      let key := arg.raw[1].getAtomVal
      if seen.contains key then Lean.Macro.throwErrorAt arg s!"duplicate option '{key}'"
      seen := key :: seen
      match arg with
      | `(vhdlTraceOption| (top := $top:str)) => selected ← `(some $top)
      | `(vhdlTraceOption| (deltas := $flag:term)) => expand ← `(some $flag)
      | `(vhdlTraceOption| (unit := $id:ident)) =>
        let unit ← traceUnit id
        let constructor := Lean.mkIdent (.str ``TimeUnit unit.symbol)
        display ← `(some $constructor)
      | `(vhdlTraceOption| (until := $n:num $id:ident))
      | `(vhdlTraceOption| (until := $n:scientific $id:ident)) =>
        let duration ← traceStop n.raw id
        let fs := Lean.Syntax.mkNumLit (toString duration.timeFs)
        stop ← `(some $fs)
      | _ => Lean.Macro.throwUnsupported
    let name ← match signal with
      | some path => `(some $path)
      | none => `(none)
    `(#eval LeanVHDL.Widgets.showTrace
        (LeanVHDL.trace $source $selected {untilFs := $stop}) $name $expand $display)

end LeanVHDL
