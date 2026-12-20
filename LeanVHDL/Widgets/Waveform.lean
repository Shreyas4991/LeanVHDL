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
Moving the cursor never reruns the simulation.
-/

namespace LeanVHDL.Widgets

open Simulation

/-- A new value starting at a particular delta, held until the next sample. -/
structure Sample where
  /-- Zero denotes the initial state at time zero. -/
  delta : Nat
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
  /-- Index of the final delta, even when it produced no events. -/
  lastDelta : Nat
  /-- Selected signals in elaboration order. -/
  rows : Array Row
  deriving Lean.ToJson, Lean.FromJson

/-- Interpret an enumeration position in the signal's declared type. -/
private def label (signal : Signal) : ResolvedCore.Semantic.Value → String
  | .enumeration i => signal.literals[i]?.getD "?"
  | .number n => toString n
  | _ => "?"

/-- Collect sparse changes in a single pass. A local name must be unique
across the hierarchy. A full instance path disambiguates repeated names. -/
def Waveform.ofTrace (result : Trace) (name : Option String := none) :
    Except String Waveform := do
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
      samples := #[{delta := 0, value := label signal signal.initial}] }
  for event in result.events do
    if let some i := indices.get? event.object.index then
      let sample : Sample := {delta := event.delta, value := label signals[i]! event.value}
      rows := rows.modify i fun row => {row with samples := row.samples.push sample}
  return {lastDelta := result.lastDelta, rows}

/-- Show the first and last cycles of long runs without expanding the whole trace. -/
def Waveform.toText (wave : Waveform) : String := Id.run do
  if wave.rows.isEmpty then return "0 fs  (no signals)"
  let endDelta := wave.lastDelta
  let deltas := if endDelta ≤ 11 then List.range (endDelta + 1)
    else List.range 6 ++ List.range' (endDelta - 5) 6
  let lines := ("0 fs" :: deltas.map (s!"Δ{·}")) :: wave.rows.toList.map fun row =>
    row.path :: deltas.map fun d =>
      (row.samples.findRev? (·.delta ≤ d)).map (·.value) |>.getD "?"
  let widths := lines.transpose.map fun col => (col.map String.length).foldl max 0
  return String.intercalate "\n" <| lines.map fun line => Id.run do
    let mut cells := #[]
    for cell in line, width in widths, i in [:line.length] do
      if endDelta > 11 && i == 7 then cells := cells.push "…"
      let pad := String.ofList (List.replicate (width - cell.length) ' ')
      cells := cells.push (if i == 0 then cell ++ pad else pad ++ cell)
    return String.intercalate "  " cells.toList

/-- A delta cursor shared by the signal values, binary step plots and labelled scalar rows. -/
@[widget_module]
def waveform : ProofWidgets.Component Waveform where
  javascript := r###"
import * as React from 'react'
const h = React.createElement
export default function Waveform({rows, lastDelta}) {
  const [selected, select] = React.useState(lastDelta)
  const delta = Math.min(selected, lastDelta)
  const count = Math.min(12, lastDelta + 1)
  const start = Math.max(0, Math.min(delta - 5, lastDelta + 1 - count))
  const ticks = Array.from({length: count}, (_, i) => start + i)
  const accent = 'var(--vscode-textLink-foreground, #3186d9)'
  const line = 'var(--vscode-panel-border, #8885)'
  const mono = 'var(--vscode-editor-font-family, monospace)'
  const control = {color: 'inherit', font: 'inherit', background: 'transparent',
    border: '1px solid ' + line, borderRadius: 4, padding: '1px 8px', cursor: 'pointer'}
  const button = (step, text, title) => {
    const target = delta + step
    const disabled = target < 0 || target > lastDelta
    return h('button', {type: 'button', title, 'aria-label': title, disabled,
      style: {...control, opacity: disabled ? 0.4 : 1}, onClick: () => select(target)}, text)
  }
  const header = h('div', {style: {display: 'flex', alignItems: 'center',
    gap: 8, padding: 8, flexWrap: 'wrap'}},
    h('strong', {title: 'Physical time stays at zero throughout this trace'}, '0 fs'),
    h('span', {style: {color: accent, fontFamily: mono}},
      'Delta cycle ' + delta + ' / ' + lastDelta),
    h('input', {type: 'range', min: 0, max: lastDelta, value: delta, 'aria-label': 'Delta cycle',
      style: {accentColor: accent, flex: 1, minWidth: 36, width: 0},
      onChange: e => select(Number(e.target.value))}),
    button(-1, '‹', 'Previous delta'), button(1, '›', 'Next delta'))
  const cell = {padding: '0 9px', lineHeight: '38px', borderTop: '1px solid ' + line}
  const tickStyle = {flex: 1, font: 'inherit', color: 'inherit', border: 0,
    background: 'transparent', padding: 0, cursor: 'pointer'}
  const ruler = h('div', {style: {...cell, padding: 0, display: 'flex'}},
    ticks.map(t => h('button', {key: t, type: 'button', 'aria-pressed': delta === t,
      title: 'Delta cycle ' + t + ' at 0 fs',
      style: {...tickStyle, color: t === delta ? accent : 'inherit'},
      onClick: () => select(t)}, 'Δ' + t)))
  function plot({path, binary, samples}) {
    const values = ticks.map(t => samples.findLast(s => s.delta <= t).value)
    const value = values[delta - start]
    const step = values.map((v, i) =>
      (i ? 'V' : 'M0 ') + (v === '1' ? 8 : 30) + 'H' + (i + 1) * 50).join(' ')
    const graph = h('svg', {width: '100%', height: 38, viewBox: '0 0 ' + count * 50 + ' 38',
      preserveAspectRatio: 'none', style: {position: 'absolute', inset: 0}},
      h('rect', {x: (delta - start) * 50, width: 50, height: 38, fill: accent, opacity: 0.12}),
      ticks.map((t, i) => h('path', {key: t, d: 'M' + i * 50 + ' 0v38', stroke: line,
        vectorEffect: 'non-scaling-stroke'})),
      binary && h('path', {d: step, fill: 'none', stroke: accent, strokeWidth: 2,
        vectorEffect: 'non-scaling-stroke'}))
    return h(React.Fragment, {key: path},
      h('span', {style: cell}, path),
      h('strong', {style: {...cell, color: accent, textAlign: 'right'}}, value),
      h('div', {style: {...cell, padding: 0, display: 'flex', position: 'relative'}}, graph,
        ticks.map((t, i) => h('button', {key: t, type: 'button',
          title: path + ' · Δ' + t + ' = ' + values[i],
          'aria-label': path + ' at delta ' + t + ' is ' + values[i],
          onClick: () => select(t), style: {...tickStyle, position: 'relative', minWidth: 0,
            overflow: 'hidden', textOverflow: 'ellipsis'}}, binary ? null : values[i]))))
  }
  return h('div', {style: {border: '1px solid ' + line, borderRadius: 6, overflowX: 'auto',
    whiteSpace: 'nowrap', fontSize: '0.95em', margin: '4px 0'}}, header,
    rows.length ? h('div', {style: {display: 'grid', fontFamily: mono,
      gridTemplateColumns: 'max-content max-content minmax(' + count * 42 + 'px, 1fr)'}},
      h('span', {style: cell}, 'Signal'), h('span', {style: cell}, 'Value'), ruler, rows.map(plot))
      : h('div', {style: cell}, 'No signals'))
}
"###

/-- Log one interactive message with a plain-text alternative for headless Lean. -/
def showTrace (result : Except String Trace) (name : Option String) : Lean.CoreM Unit := do
  let wave ← match result.bind (Waveform.ofTrace · name) with
    | .ok wave => pure wave
    | .error message => throwError "{message}"
  let widget ← Lean.Widget.WidgetInstance.ofHash waveform.javascriptHash (pure (Lean.toJson wave))
  Lean.logInfo (.ofWidget widget (Lean.toMessageData wave.toText))

end LeanVHDL.Widgets

namespace LeanVHDL

/--
`#trace_vhdl design` displays the signals of a zero-delay VHDL simulation in the
Infoview. Each column represents a delta cycle at the same physical time.
Select a delta to read the values of all signals at that cycle.
Pass a unique signal name or full path to restrict the view, as in
`#trace_vhdl design "c"`. With multiple entities use `(top := "bench")`.
In the terminal the same command prints a table. Use `LeanVHDL.trace` to
access the complete trace from a Lean program.
-/
syntax (name := traceVhdl) "#trace_vhdl " term:max (ppSpace str)?
  (" (" &"top" " := " str ")")? : command

macro_rules
  | `(#trace_vhdl $source:term $[$signal:str]? $[(top := $top:str)]?) => do
    let selected ← match top with
      | some name => `(some $name)
      | none => `(none)
    let name ← match signal with
      | some path => `(some $path)
      | none => `(none)
    `(#eval LeanVHDL.Widgets.showTrace (LeanVHDL.trace $source $selected) $name)

end LeanVHDL
