/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

/-!
# Interactive waveform viewer

The Infoview and the project website share a React component that draws a
window into a sparse simulation trace. The host supplies export and optional
source navigation. Cursor positions refer to original trace indices so
changing the time unit or expanding a delta preserves the selection.
-/

namespace LeanVHDL.Widgets

/-- Shared waveform components. The host binds `React` and supplies a save
callback. Only the Infoview supplies an editor for source navigation. -/
def viewerCore : String := r###"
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

const clamp = (x, lo, hi) => Math.max(lo, Math.min(hi, x))
const ink = 'var(--vscode-editor-foreground, currentColor)'
const accent = 'var(--vscode-textLink-foreground, #3186d9)'
const amber = 'var(--vscode-editorWarning-foreground, #c98018)'
const line = '1px solid var(--vscode-panel-border, #8885)'
const mono = 'var(--vscode-editor-font-family, monospace)'
const activeBg = 'var(--vscode-list-activeSelectionBackground, #2467a8)'
const activeFg = 'var(--vscode-list-activeSelectionForeground, white)'
const flex = {display: 'flex', alignItems: 'center', gap: 5}
const bar = {...flex, flexWrap: 'wrap', padding: '6px 8px', borderBottom: line}
const plain = {font: 'inherit', color: 'inherit', background: 'transparent', border: 0,
  padding: 0, cursor: 'pointer'}
const control = {...plain, border: line, borderRadius: 4, padding: '3px 7px', minHeight: 24}
const field = {...control, color: 'var(--vscode-input-foreground, inherit)',
  background: 'var(--vscode-input-background, transparent)'}
const clipped = {whiteSpace: 'nowrap', overflow: 'hidden', textOverflow: 'ellipsis'}

function button(text, title, action, disabled = false, pressed = undefined) {
  return h('button', {type: 'button', title, 'aria-label': title, 'aria-pressed': pressed,
    disabled, onClick: action, style: {...control, opacity: disabled ? 0.45 : 1,
      cursor: disabled ? 'default' : 'pointer', color: pressed ? activeFg : ink,
      background: pressed ? activeBg : 'transparent'}}, text)
}

// Both sparse sample lookup and hit testing use the first index satisfying a predicate.
function lowerBound(length, predicate) {
  let lo = 0, hi = length
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2)
    if (predicate(mid)) hi = mid
    else lo = mid + 1
  }
  return lo
}

function valueAt(samples, raw) {
  return samples[lowerBound(samples.length, i => samples[i].tick > raw) - 1].value
}

// Cluster adjacent deltas by physical time. A collapsed group reads the final
// raw sample, including when a signal changes more than once at that time.
function groupTicks(ticks) {
  const groups = []
  ticks.forEach((tick, i) => {
    if (i === 0 || tick.timeFs !== ticks[i - 1].timeFs)
      groups.push({first: i, last: i, fs: BigInt(tick.timeFs)})
    else groups[groups.length - 1].last = i
  })
  return groups
}

function timeline(groups, expanded, exceptions) {
  const points = []
  for (const group of groups) {
    const open = expanded !== exceptions.has(group.first)
    if (!open) points.push({raw: group.last, group, open})
    else for (let raw = group.first; raw <= group.last; raw++)
      points.push({raw, group, open})
  }
  return points
}

// Skip samples outside the viewport. Coalesce each hidden run of deltas
// before drawing so a zero-time glitch cannot appear in the settled plot.
function segments(samples, visible) {
  const first = visible[0].raw, last = visible[visible.length - 1].raw
  let j = lowerBound(samples.length, i => samples[i].tick > first)
  const runs = [{i: 0, value: samples[j - 1].value}]
  while (j < samples.length && samples[j].tick <= last) {
    const raw = samples[j].tick
    const i = lowerBound(visible.length, k => visible[k].raw >= raw)
    while (j < samples.length && samples[j].tick <= visible[i].raw) j++
    const value = samples[j - 1].value
    if (value !== runs[runs.length - 1].value) runs.push({i, value})
  }
  return runs
}

function hierarchy(rows) {
  const node = () => ({children: new Map(), leaves: [], members: []})
  const root = node()
  rows.forEach((row, id) => {
    let parent = root
    for (const part of row.hierarchy) {
      if (!parent.children.has(part)) parent.children.set(part, node())
      parent = parent.children.get(part)
      parent.members.push(id)
    }
    parent.leaves.push(id)
  })
  return root
}

// A group checkbox only modifies the signals under that elaborated instance.
function SignalBrowser({rows, order, setOrder}) {
  const [query, setQuery] = React.useState('')
  const visible = new Set(order)
  const tree = React.useMemo(() => hierarchy(rows), [rows])
  const matches = id => rows[id].path.toLowerCase().includes(query.toLowerCase())
  function toggle(ids, show) {
    const affected = new Set(ids)
    setOrder(show ? order.concat(ids.filter(id => !visible.has(id)))
      : order.filter(id => !affected.has(id)))
  }
  function branch(node, name) {
    const ids = node.members.filter(matches)
    if (!ids.length) return null
    const count = ids.filter(id => visible.has(id)).length
    return h('details', {key: name, open: true, style: {paddingLeft: 10}},
      h('summary', {style: {cursor: 'pointer', padding: '4px 0'}},
        h('input', {type: 'checkbox', 'aria-label': 'Show instance ' + name,
          ref: el => { if (el) el.indeterminate = count > 0 && count < ids.length },
          checked: count === ids.length, onClick: e => e.stopPropagation(),
          onChange: e => toggle(ids, e.target.checked)}),
        ' ', name, ' ', h('span', {style: {opacity: 0.7}}, count + '/' + ids.length)),
      contents(node))
  }
  function contents(node) {
    return h(React.Fragment, null,
      node.leaves.filter(matches).map(id => h('label', {key: id, title: rows[id].path,
        style: {...flex, padding: '2px 0 2px 20px', cursor: 'pointer'}},
        h('input', {type: 'checkbox', checked: visible.has(id), 'aria-label': rows[id].path,
          onChange: e => toggle([id], e.target.checked)}), rows[id].name)),
      Array.from(node.children, ([name, child]) => branch(child, name)))
  }
  return h('div', {style: {borderBottom: line}},
    h('div', {style: bar},
      h('input', {type: 'search', placeholder: 'Filter by path', 'aria-label': 'Filter by path',
        style: {...field, minWidth: 75, flex: 1}, value: query,
        onChange: e => setQuery(e.target.value)}),
      button('All', 'Show all signals', () => setOrder(rows.map((_, i) => i))),
      button('None', 'Hide all signals', () => setOrder([]))),
    h('div', {style: {fontFamily: mono, maxHeight: 185, overflow: 'auto', padding: 5}},
      rows.some((_, i) => matches(i)) ? contents(tree) : 'No matching signals'))
}

const rowHeight = 42
const trackStyle = {cursor: 'crosshair', userSelect: 'none', touchAction: 'pan-y'}

// Even a full-trace view uses one SVG path per binary signal. No DOM node
// is allocated per event. Numeric labels are limited to readable intervals.
function Plot({row, visible, x, marks, cursors, gestures, nearest, describe}) {
  const runs = React.useMemo(() => segments(row.samples, visible), [row.samples, visible])
  const d = row.binary ? runs.map(({i, value}, j) =>
    (j ? 'H' + x(i) + 'V' : 'M0 ') + (value === '1' ? 9 : 32)).join(' ') + ' H100' : ''
  return h('div', {...gestures, style: {position: 'relative', height: rowHeight, ...trackStyle},
    onMouseMove: e => {
      const p = visible[nearest(e)]
      e.currentTarget.title = row.path + ' · ' + describe(p) + ' = ' + valueAt(row.samples, p.raw)
    }},
    h('svg', {width: '100%', height: rowHeight, viewBox: '0 0 100 42',
      style: {overflow: 'visible', display: 'block'}, preserveAspectRatio: 'none'},
      marks.map(i => h('path', {key: i, d: 'M' + x(i) + ' 0v42', stroke: 'currentColor',
        opacity: 0.14, vectorEffect: 'non-scaling-stroke'})),
      row.binary && h('path', {d, fill: 'none', stroke: accent,
        strokeWidth: 1.8, vectorEffect: 'non-scaling-stroke'})),
    !row.binary && runs.map(({i, value}, j) => {
      const width = (j + 1 < runs.length ? x(runs[j + 1].i) : 100) - x(i)
      if (width < 5) return null
      return h('span', {key: i, title: value, style: {...clipped, position: 'absolute', top: 8,
        textAlign: 'center', left: x(i) + '%', width: width + '%', fontFamily: mono,
        border: line, borderRadius: 4, padding: '3px 0', boxSizing: 'border-box'}}, value)
    }), cursors)
}

// Keep the newest messages visible on long runs. Page through earlier
// entries without mounting thousands of statement links on every zoom.
function Messages({messages, time, jump, reveal}) {
  const size = 25
  const [page, setPage] = React.useState(0)
  const end = messages.length - page * size
  const start = Math.max(0, end - size)
  const color = severity => severity === 'note' ? ink : severity === 'warning' ? amber
    : 'var(--vscode-editorError-foreground, #d55)'
  return h('section', {'aria-label': 'Simulation messages', style: {borderTop: line}},
    h('div', {style: bar},
      h('strong', null, 'Messages · ' + messages.length),
      messages.length > size && h(React.Fragment, null,
        button('Earlier', 'Earlier messages', () => setPage(page + 1), !start),
        (start + 1) + '–' + end,
        button('Later', 'Later messages', () => setPage(page - 1), !page))),
    h('div', {style: {maxHeight: 220, overflowY: 'auto'}},
      messages.slice(start, end).map((m, i) => {
        const when = time(BigInt(m.timeFs)) + ' Δ' + m.delta
        return h('div', {key: start + i, style: {...bar, overflowWrap: 'anywhere'}},
          button(when, 'Move cursor A to ' + when, () => jump(m)),
          h('strong', {style: {color: color(m.severity)}}, m.severity),
          h('code', null, m.path),
          h('span', {style: {whiteSpace: 'pre-wrap'}}, m.kind + ': ' + m.text),
          m.location && reveal
            ? h('button', {type: 'button', title: 'Reveal VHDL statement',
                style: {...plain, color: accent}, onClick: () => reveal(m)}, m.site)
            : h('span', {style: {opacity: 0.8}}, m.site))
      })))
}

// Only project bits in the mounted window. A change to a sibling bit
// must not split an otherwise continuous run on this line.
function bitRow(row, offset) {
  const {left, ascending} = row.vectorRange
  const index = left + (ascending ? offset : -offset)
  const samples = []
  let binary = true
  for (const sample of row.samples) {
    const value = sample.value[offset]
    if (samples.length && samples[samples.length - 1].value === value) continue
    samples.push({tick: sample.tick, value})
    if (value !== '0' && value !== '1') binary = false
  }
  return {...row, path: row.path + '(' + index + ')', vectorRange: null, samples, binary}
}

// Save the complete run, independently of signal and delta filters.
function ExportBar({saveTrace, destination}) {
  const [stem, setStem] = React.useState('waveform')
  const [busy, setBusy] = React.useState(false)
  const [message, setMessage] = React.useState('')
  const [failed, setFailed] = React.useState(false)
  async function save(format) {
    setBusy(true)
    setFailed(false)
    setMessage('Saving ' + format.toUpperCase() + '…')
    try {
      setMessage(await saveTrace(stem, format))
    } catch (e) {
      setFailed(true)
      setMessage(e.message || String(e))
    } finally {
      setBusy(false)
    }
  }
  const disabled = busy || !stem
  return h('div', {style: bar, role: 'group', 'aria-label': 'Export full simulation'},
    h('label', {style: flex}, 'Export',
      h('input', {type: 'text', value: stem, disabled: busy, 'aria-label': 'Export file name',
        title: destination,
        style: {...field, cursor: 'text', width: '10em', minWidth: 48},
        onChange: e => { setStem(e.target.value); setMessage('') }})),
    button('Save VCD', 'Save all signals at settled physical times', () => save('vcd'), disabled),
    button('Save JSON', 'Save all deltas, signals and messages', () => save('json'), disabled),
    message && h('span', {role: failed ? 'alert' : 'status',
      style: {color: failed ? amber : ink, overflowWrap: 'anywhere'}}, message))
}

function Viewer({editor, saveTrace, destination, rows, ticks, expanded, status,
    units, autoUnit, unit, messages, outputLines = [], exitSite}) {
  const [error, setError] = React.useState('')
  const [choice, setChoice] = React.useState(unit)
  const symbol = choice === 'auto' ? autoUnit : choice
  const scale = BigInt(units.find(([name]) => name === symbol)[1])
  const time = fs => formatTime(fs, scale, symbol)
  const groups = React.useMemo(() => groupTicks(ticks), [ticks])
  const [allDeltas, setAllDeltas] = React.useState(expanded)
  const [exceptions, setExceptions] = React.useState(new Set())
  const points = React.useMemo(() => timeline(groups, allDeltas, exceptions),
    [groups, allDeltas, exceptions])
  const isDeltaView = allDeltas || exceptions.size > 0
  const zeroTime = groups.length === 1
  const describe = p => time(p.group.fs) + (p.open ? ' Δ' + ticks[p.raw].delta : '')
  const [showTree, setShowTree] = React.useState(false)
  const [arrange, setArrange] = React.useState(false)
  const [order, setOrder] = React.useState(() => rows.map((_, i) => i))
  const [scroll, setScroll] = React.useState(0)
  const [a, setA] = React.useState(points[0].raw)
  const [b, setB] = React.useState(null)
  const [editB, setEditB] = React.useState(false)
  const index = raw => clamp(lowerBound(points.length, i => points[i].raw >= raw),
    0, points.length - 1)
  const ai = index(a), bi = b === null ? null : index(b)
  const active = editB && bi !== null ? bi : ai
  const current = points[active]
  const [size, setSize] = React.useState(13)
  const [offset, setOffset] = React.useState(0)
  const count = Math.min(points.length, size)
  const limit = points.length - count
  const start = clamp(offset, 0, limit)
  const end = start + count - 1
  const visible = React.useMemo(() => points.slice(start, end + 1), [points, start, end])
  const span = visible[count - 1].group.fs - visible[0].group.fs
  // Leave half a column (at least 8% of the plot) for the value that
  // starts at the last tick. This is display space only. The ruler, plots
  // and pointer lookup share the same scale and the same final instant.
  const lastX = 100 - Math.max(8, 50 / count)
  const x = i => isDeltaView || !span ? lastX * (i + 0.5) / (count - 0.5)
    : lastX * (Number(visible[i].group.fs - visible[0].group.fs) / Number(span))
  function center(i, n = count) {
    setOffset(clamp(i - Math.floor(n / 2), 0, Math.max(0, points.length - n)))
  }
  function pick(i, useB = editB) {
    const pos = clamp(i, 0, points.length - 1)
    if (useB) setB(points[pos].raw)
    else setA(points[pos].raw)
    setEditB(useB)
    if (pos < start || pos > end) center(pos)
  }
  // The ruler and every signal share the same coordinates. Search actual
  // tick positions because physical times can be spaced unevenly.
  function nearest(e) {
    const box = e.currentTarget.getBoundingClientRect()
    const pos = clamp((e.clientX - box.left) * 100 / box.width, 0, 100)
    const right = lowerBound(count, i => x(i) >= pos)
    if (!right) return 0
    if (right === count) return count - 1
    return pos - x(right - 1) <= x(right) - pos ? right - 1 : right
  }
  // A ruler label can extend well to one side of its tick.
  function target(e) {
    const label = e.target.closest('[data-point]')
    return label ? Number(label.dataset.point) : nearest(e)
  }
  const drag = React.useRef(null)
  function measureTo(e) {
    const gesture = drag.current
    if (!gesture || gesture.id !== e.pointerId) return
    if (!gesture.moved && Math.abs(e.clientX - gesture.left) < 3) return
    gesture.moved = true
    setA(gesture.raw)
    setB(visible[nearest(e)].raw)
    setEditB(true)
  }
  const gestures = {
    onPointerDown(e) {
      if (e.button !== 0 || !e.isPrimary) return
      drag.current = {id: e.pointerId, left: e.clientX, raw: visible[target(e)].raw, moved: false}
      // Keep tracking the endpoint when the pointer leaves the original row.
      const surface = e.target.closest('[data-point]') || e.currentTarget
      if (e.isTrusted) surface.setPointerCapture(e.pointerId)
    },
    onPointerMove: measureTo,
    onPointerUp(e) {
      measureTo(e)
      if (drag.current?.id === e.pointerId) drag.current.id = null
    },
    onPointerCancel() { drag.current = null },
    onLostPointerCapture(e) {
      if (drag.current?.id === e.pointerId) drag.current = null
    },
    onClick(e) {
      // A browser click follows pointerup. It must not move either endpoint
      // again. Keyboard activation of a ruler button has no pointerdown.
      const moved = drag.current?.moved
      drag.current = null
      if (!moved || !e.detail) pick(start + target(e), e.shiftKey || editB)
    }
  }
  function zoom(n) {
    const width = clamp(n, Math.min(2, points.length), points.length)
    setSize(width)
    center(active >= start && active <= end ? active : Math.floor((start + end) / 2), width)
  }
  function expandHere() {
    const {first, last} = current.group
    const next = new Set(exceptions)
    if (next.has(first)) next.delete(first)
    else next.add(first)
    setExceptions(next)
    // Show the first update of an opened group, then step to the settled one.
    if (editB) setB(current.open ? last : first)
    else setA(current.open ? last : first)
    setOffset(Math.max(0, active - Math.floor(count / 2) - (current.open ? last - first : 0)))
  }
  function move(i, by) {
    const ids = order.slice()
    ids.splice(i + by, 0, ...ids.splice(i, 1))
    setOrder(ids)
  }
  function jump(message) {
    const fs = BigInt(message.timeFs)
    const group = groups[lowerBound(groups.length, i => groups[i].fs >= fs)]
    const raw = group.first + message.delta
    const point = index(group.first)
    if (!points[point].open && group.first !== group.last) {
      const next = new Set(exceptions)
      if (allDeltas) next.delete(group.first)
      else next.add(group.first)
      setExceptions(next)
    }
    setA(raw)
    setEditB(false)
    setOffset(Math.max(0, point + message.delta - Math.floor(count / 2)))
  }
  async function reveal(row) {
    try {
      setError('')
      await editor.revealLocation(row.location)
    } catch {
      setError('Could not open the source of ' + row.path)
    }
  }
  const toolbar = h('div', {style: bar},
    button('Signals ' + order.length + '/' + rows.length, 'Browse signals',
      () => setShowTree(!showTree), false, showTree),
    h('select', {'aria-label': 'Time unit', title: 'Time unit', value: choice, style: field,
      onChange: e => setChoice(e.target.value)},
      h('option', {value: 'auto'}, 'Auto (' + autoUnit + ')'),
      units.map(([name]) => h('option', {key: name, value: name}, name))),
    button('−', 'Zoom out', () => zoom(2 * count - 1), count === points.length),
    button('+', 'Zoom in', () => zoom(Math.ceil(count / 2)), count <= 2),
    button('Fit', 'Fit entire trace', () => zoom(points.length), count === points.length),
    button('All Δ', 'Show all delta cycles', () => {
      const next = !allDeltas
      setAllDeltas(next)
      setExceptions(new Set())
      const pos = next ? current.raw : groups.indexOf(current.group)
      setOffset(Math.max(0, pos - Math.floor(count / 2)))
    }, false, allDeltas),
    button(current.open ? 'Collapse Δ' : 'Expand Δ', 'Toggle deltas at the active cursor',
      expandHere, current.group.last === current.group.first),
    button('Arrange', 'Reorder or hide signals', () => setArrange(!arrange), false, arrange))
  const difference = bi === null ? 0n : points[bi].group.fs - points[ai].group.fs
  const deltaGap = bi === null ? 0 :
    Math.abs(ticks[points[bi].raw].delta - ticks[points[ai].raw].delta)
  const measure = h('div', {style: bar},
    button('A  ' + describe(points[ai]), 'Select cursor A',
      () => { setEditB(false); center(ai) }, false, !editB),
    button(bi === null ? 'Set B' : 'B  ' + describe(points[bi]),
      bi === null ? 'Set the interval end with the next click' : 'Select cursor B', () => {
      if (bi === null) pick(ai, true)
      else { setEditB(true); center(bi) }
    }, false, editB),
    bi === null && h('span', {style: {opacity: 0.8}}, 'Drag to measure'),
    bi !== null && button('×', 'Remove cursor B', () => { setB(null); setEditB(false) }),
    bi !== null && h('strong', {style: {fontFamily: mono}, 'aria-label': 'Cursor interval', 'aria-live': 'polite'},
      'Δt ' + time(difference < 0n ? -difference : difference) +
        (!difference && deltaGap ? ' · ' + deltaGap + ' Δ' : '')),
    h('div', {style: {...flex, marginLeft: 'auto'}},
      button('‹', 'Previous instant', () => pick(active - 1), active === 0),
      button('›', 'Next instant', () => pick(active + 1), active === points.length - 1)))
  const page = Math.max(1, count - 1)
  const pan = limit > 0 && h('div', {style: bar},
    button('«', 'Pan left', () => setOffset(Math.max(0, start - page)), !start),
    h('input', {type: 'range', min: 0, max: limit, value: start, 'aria-label': 'Pan timeline',
      'aria-valuetext': describe(visible[0]) + ' – ' + describe(visible[count - 1]),
      style: {accentColor: accent, flex: 1, minWidth: 48, width: 0},
      onChange: e => setOffset(Number(e.target.value))}),
    button('»', 'Pan right', () => setOffset(Math.min(limit, start + page)), start === limit))
  // Clip the highlight to the viewport even when one endpoint is offscreen.
  const cursorX = i => i < start ? 0 : i > end ? 100 : x(i - start)
  const cursors = [ai, bi].map((i, j) => {
    if (i === null || i < start || i > end) return null
    return h('span', {key: j, style: {position: 'absolute', pointerEvents: 'none',
      left: cursorX(i) + '%', top: 0, bottom: 0, opacity: 0.9,
      borderLeft: j ? '2px dashed ' + amber : '1px solid currentColor'}})
  })
  if (bi !== null) {
    const left = cursorX(Math.min(ai, bi)), right = cursorX(Math.max(ai, bi))
    cursors.unshift(h('span', {key: 'interval', style: {position: 'absolute',
      pointerEvents: 'none', left: left + '%', width: (right - left) + '%',
      top: 0, bottom: 0, background: accent, opacity: 0.12}}))
  }
  const longest = React.useMemo(() =>
    rows.reduce((n, row) => Math.max(n, row.path.length), 0), [rows])
  // Reserve both value columns so adding B cannot shift the plot under the pointer.
  const headWidth = clamp(longest * 8 + (arrange ? 100 : 65),
    arrange ? 190 : 130, 255)
  const plotStyle = {flex: 1, position: 'relative', margin: '0 12px'}
  const headStyle = {...flex, width: headWidth, boxSizing: 'border-box', padding: '0 7px',
    borderRight: line, flexShrink: 0, height: '100%'}
  const marks = []
  const spacing = lastX / 4
  for (let i = 0; i < count; i++) {
    if (i === 0 || i === count - 1 ||
        (x(i) - x(marks[marks.length - 1]) >= spacing && lastX - x(i) >= spacing)) marks.push(i)
  }
  const ruler = h('div', {style: {...flex, height: 34, borderBottom: line}},
    h('div', {style: headStyle}, 'Signal',
      h('span', {style: {marginLeft: 'auto'}}, bi === null ? 'A' : 'A / B')),
    h('div', {...gestures, style: {...plotStyle, height: '100%', ...trackStyle}}, marks.map(i => {
      const label = describe(visible[i])
      const first = i === 0, last = i === count - 1
      const align = first ? 0 : last ? -100 : -50
      return h('button', {key: i, type: 'button', title: label, 'aria-label': label,
        'data-point': i,
        style: {...plain, ...clipped, position: 'absolute', whiteSpace: 'pre',
          left: x(i) + '%', transform: 'translateX(' + align + '%)', top: 0,
          height: '100%', maxWidth: count < 3 ? '50%' : '23%', fontSize: '0.9em'}},
        zeroTime && visible[i].open ? 'Δ' + ticks[visible[i].raw].delta :
          visible[i].open ? label.replace(' Δ', '\nΔ') : label)
    })))
  const [unfolded, setUnfolded] = React.useState(new Set())
  function toggleVector(id) {
    const next = new Set(unfolded)
    if (next.has(id)) next.delete(id)
    else next.add(id)
    setUnfolded(next)
  }
  // Arrange mode moves a vector as a unit. The expanded rows reappear
  // with their parent at its new position when ordering is complete.
  const ends = React.useMemo(() => {
    let count = 0
    return order.map(id => {
      const width = !arrange && unfolded.has(id) ? rows[id].samples[0].value.length : 0
      count += 1 + width
      return count
    })
  }, [order, unfolded, arrange, rows])
  const total = ends.length ? ends[ends.length - 1] : 0
  const first = clamp(Math.floor(scroll / rowHeight) - 2, 0, Math.max(0, total - 12))
  const mounted = React.useMemo(() => {
    const result = []
    for (let k = first; k < Math.min(total, first + 15); k++) {
      const i = lowerBound(ends.length, j => ends[j] > k)
      const id = order[i]
      const offset = k - (i ? ends[i - 1] : 0)
      const row = offset ? bitRow(rows[id], offset - 1) : rows[id]
      result.push({row, id, i, offset})
    }
    return result
  }, [first, total, ends, order, rows])
  function signal({row, id, i, offset}) {
    const range = row.vectorRange
    const bounds = range ? '(' + range.left + (range.ascending ? ' to ' : ' downto ') +
      range.right + ')' : ''
    const action = (unfolded.has(id) ? 'Collapse ' : 'Expand ') + row.path + bounds
    const show = row.location && editor
    const values = [ai, bi].filter(k => k !== null)
      .map(k => valueAt(row.samples, points[k].raw)).join(' / ')
    return h('div', {key: id + '/' + offset, style: {...flex, height: rowHeight,
      boxSizing: 'border-box', borderBottom: line, fontFamily: mono}},
      h('div', {style: headStyle},
        !arrange && range && row.samples[0].value.length > 0 &&
          h('button', {type: 'button', title: action, 'aria-label': action,
            'aria-expanded': unfolded.has(id), style: {...plain, color: accent},
            onClick: () => toggleVector(id)}, unfolded.has(id) ? '▾' : '▸'),
        offset > 0 && h('span', {style: {width: 12, flexShrink: 0}}),
        arrange && h('div', {style: {...flex, gap: 1}},
          button('↑', 'Move up ' + row.path, () => move(i, -1), i === 0),
          button('↓', 'Move down ' + row.path, () => move(i, 1), i === order.length - 1),
          button('×', 'Hide ' + row.path, () => setOrder(order.filter(k => k !== id)))),
        h(show ? 'button' : 'span', {
          ...(show ? {type: 'button', onClick: () => reveal(row),
            'aria-label': 'Go to declaration of ' + row.path} : {}),
          title: row.path + bounds + (show ? ' · Go to declaration' : ''),
          style: {...(show ? plain : {}), ...clipped, textAlign: 'left', direction: 'rtl',
            flex: 1, color: show ? accent : ink}},
          h('bdi', {dir: 'ltr'}, row.path)),
        !arrange && h('strong', {style: {...clipped, maxWidth: '52%'}, title: values}, values)),
      h('div', {style: plotStyle}, h(Plot, {row, visible, x, marks, cursors,
        gestures, nearest, describe})))
  }
  // Keep the number of mounted plots bounded when a hierarchy contains many signals.
  const plots = order.length ? h('div', {style: {maxHeight: rowHeight * 10, overflowY: 'auto'},
    onScroll: e => setScroll(e.currentTarget.scrollTop)},
    h('div', {style: {height: total * rowHeight}},
      h('div', {style: {transform: 'translateY(' + first * rowHeight + 'px)'}},
        mounted.map(signal))))
    : h('div', {style: bar}, rows.length ? 'Select signals in the browser.' : 'No signals',
      rows.length > 0 && button('Show all', 'Restore signals',
        () => setOrder(rows.map((_, i) => i))))
  return h('div', {style: {border: line, borderRadius: 6, color: ink, fontSize: '0.95em',
    margin: '5px 0', whiteSpace: 'normal', textAlign: 'left'}},
    toolbar, measure, h(ExportBar, {saveTrace, destination}),
    showTree && h(SignalBrowser, {rows, order, setOrder}), pan,
    h('div', {style: {overflowX: 'auto'}},
      h('div', {style: {minWidth: 'calc(' + headWidth + 'px + var(--plot-min, 246px))'}},
        ruler, plots)),
    outputLines.length > 0 && h('section', {style: {borderTop: line, padding: 8}},
      h('strong', null, 'TEXTIO output'),
      h('pre', {style: {margin: '6px 0 0', maxHeight: 180, overflow: 'auto'}},
        outputLines.join(String.fromCharCode(10)) + String.fromCharCode(10))),
    messages.length > 0 && h(Messages, {key: messages.length, messages, time, jump,
      reveal: editor && reveal}),
    error && h('div', {role: 'alert', style: {padding: 6, color: amber}}, error),
    h('div', {style: {...flex, flexWrap: 'wrap', padding: '6px 8px', opacity: 0.85}},
      h('span', null, isDeltaView ? 'Update order' : 'Physical time'),
      h('span', {style: {marginLeft: 'auto'}},
        status + ' · ' + time(groups[groups.length - 1].fs),
        exitSite && h(React.Fragment, null, ' Δ' + exitSite.delta + ' · ' + exitSite.path + ' · ',
          exitSite.location && editor
            ? h('button', {type: 'button', title: 'Reveal STD.ENV call',
                style: {...plain, color: accent}, onClick: () => reveal(exitSite)}, exitSite.site)
            : exitSite.site))))
}

// Discard UI state tied to the previous design when Lean replaces the trace.
function WaveformView({wave, editor, saveTrace, destination}) {
  const key = JSON.stringify([wave.rows.map(r => [r.path, r.vectorRange]),
    wave.unit, wave.expanded,
    wave.ticks.length, wave.ticks[wave.ticks.length - 1].timeFs])
  return h(Viewer, {...wave, editor, saveTrace, destination, key})
}
"###

/-- Bind the shared viewer to Infoview navigation and the Lean export handler. -/
def viewerScript : String := r###"
import { EditorContext, useRpcSession } from '@leanprover/infoview'
import * as React from 'react'
"### ++ viewerCore ++ r###"
export default function Waveform({wave, source}) {
  const editor = React.useContext(EditorContext)
  const rpc = useRpcSession()
  async function saveTrace(stem, format) {
    const path = await rpc.call('LeanVHDL.Widgets.saveTrace', {source, stem, format})
    return 'Saved ' + path
  }
  return h(WaveformView, {wave, editor, saveTrace,
    destination: 'Name without extension, saved beside this Lean file'})
}
"###

end LeanVHDL.Widgets
