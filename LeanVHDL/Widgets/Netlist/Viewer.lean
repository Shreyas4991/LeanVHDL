/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

/-!
# Interactive netlist controls

The viewer requests one module at a time. Navigation, fan traversal,
selection and viewport changes are local to the current sheet. Switching
versions discards selection because intermediate wire IDs are local.
-/

namespace LeanVHDL.Widgets.Netlist

/-- The React component shared by Infoview and browser interaction tests. -/
def viewerCore : String := r###"
const h = React.createElement
const {useState, useMemo, useRef, useEffect, useLayoutEffect} = React
const ink = 'var(--vscode-editor-foreground,#293b54)'
const paper = 'var(--vscode-editor-background,#fff)'
const accent = 'var(--vscode-textLink-foreground,#2169ae)'
const line = '1px solid var(--vscode-panel-border,#8998ab55)'
const mono = 'var(--vscode-editor-font-family,monospace)'
const theme = {color: ink, background: paper, border: line, borderRadius: 6, overflow: 'hidden',
  '--lv-ink': ink, '--lv-paper': paper, '--lv-wire': 'var(--vscode-descriptionForeground,#657b99)',
  '--lv-keep': 'var(--vscode-charts-green,#097869)',
  '--lv-removed': 'var(--vscode-charts-red,#b63747)',
  '--lv-changed': 'var(--vscode-editorWarning-foreground,#925400)'}
const row = {display: 'flex', alignItems: 'center', flexWrap: 'wrap', gap: 5, padding: '6px 8px', borderBottom: line}
const field = {font: 'inherit', color: ink, background: paper, borderRadius: 4, padding: '3px 6px',
  minHeight: 25, maxWidth: '100%', minWidth: 0, border: line, boxSizing: 'border-box'}

function button(text, title, action, disabled = false, active) {
  return h('button', {type: 'button', title, 'aria-label': title, 'aria-pressed': active,
    disabled, onClick: action, style: {...field, cursor: disabled ? 'default' : 'pointer',
      opacity: disabled ? 0.5 : 1, color: active ? 'white' : ink, background: active ? '#2367a5' : paper}}, text)
}

function message(error) { return error?.message || String(error) }

// Traverse the selected cone. A visited set bounds traversal through storage feedback.
function cone(view, selected, direction) {
  const nodes = new Set(), edges = new Set(), links = new Map()
  if (!selected) return {nodes, edges}
  const up = direction === 'in'
  const start = selected.wire == null ? null : view.wires[selected.wire]
  if (start) {
    edges.add(selected.wire)
    nodes.add(start.driver)
    nodes.add(start.sink)
  } else nodes.add(selected.node)
  if (direction === 'none') return {nodes, edges}
  view.wires.forEach((edge, i) => {
    const origin = up ? edge.sink : edge.driver
    if (!links.has(origin)) links.set(origin, [])
    links.get(origin).push([up ? edge.driver : edge.sink, i])
  })
  const stack = [start ? (up ? start.driver : start.sink) : selected.node]
  const seen = new Set()
  while (stack.length) {
    const id = stack.pop()
    if (seen.has(id)) continue
    seen.add(id)
    for (const [other, i] of links.get(id) || []) {
      edges.add(i)
      nodes.add(other)
      stack.push(other)
    }
  }
  return {nodes, edges}
}

function highlight(root, view, selected, direction) {
  const {nodes, edges} = cone(view, selected, direction)
  root.querySelectorAll('[data-node]').forEach((el, i) => {
    const active = selected?.node === i
    el.style.opacity = !selected || nodes.has(i) || direction === 'none' ? 1 : 0.32
    el.style.cursor = 'pointer'
    el.setAttribute('aria-pressed', String(active))
    const rect = el.querySelector('rect')
    rect.style.stroke = active ? accent : 'none'
    rect.style.fill = active ? 'var(--vscode-editor-selectionBackground,#2874c922)' : 'transparent'
  })
  root.querySelectorAll('[data-wire]').forEach((el, i) => {
    el.style.cursor = 'pointer'
    el.style.stroke = edges.has(i) ? accent : ''
    el.style.strokeWidth = edges.has(i) ? 3 : ''
    el.style.opacity = !selected || edges.has(i) || direction === 'none' ? 1 : 0.22
  })
}

function target(el) {
  const node = el.closest('[data-node]')
  if (node) return {node: Number(node.dataset.node)}
  const wire = el.closest('[data-wire]')
  return wire ? {wire: Number(wire.dataset.wire)} : null
}

// Transform only the viewport. The full graph stays mounted at natural resolution.
function useViewport(view, focus) {
  const host = useRef(null), surface = useRef(null), drag = useRef(null)
  const [pose, move] = useState({scale: 1, x: 0, y: 0})
  const [size, setSize] = useState({width: 1, height: 1})
  const frame = useRef(null)
  function fit(initial = false) {
    const w = host.current.clientWidth, h = host.current.clientHeight
    const ratio = Math.min(w / size.width, h / size.height, 1.4)
    const scale = initial ? Math.max(0.55, ratio) : ratio
    move({scale, x: Math.max(0, (w - size.width * scale) / 2),
      y: Math.max(0, (h - size.height * scale) / 2)})
  }
  function zoom(factor, x = host.current.clientWidth / 2, y = host.current.clientHeight / 2) {
    move(p => {
      const scale = Math.max(0.005, Math.min(5, p.scale * factor))
      return {scale, x: x - (x - p.x) * scale / p.scale, y: y - (y - p.y) * scale / p.scale}
    })
  }
  useLayoutEffect(() => {
    const svg = new DOMParser().parseFromString(view.svg, 'image/svg+xml').documentElement
    surface.current.replaceChildren(document.importNode(svg, true))
    const box = svg.viewBox.baseVal
    setSize({width: box.width, height: box.height})
  }, [view])
  useLayoutEffect(() => {
    fit(true)
    const hostElement = host.current
    const resize = new ResizeObserver(() => {
      if (frame.current !== hostElement.clientWidth) fit(true)
      frame.current = hostElement.clientWidth
    })
    resize.observe(hostElement)
    function wheel(event) {
      event.preventDefault()
      const box = hostElement.getBoundingClientRect()
      zoom(Math.exp(-event.deltaY * 0.002), event.clientX - box.left, event.clientY - box.top)
    }
    hostElement.addEventListener('wheel', wheel, {passive: false})
    return () => { resize.disconnect(); hostElement.removeEventListener('wheel', wheel) }
  }, [size])
  useLayoutEffect(() => {
    if (!focus) return
    const el = surface.current.querySelector('[data-node="' + focus.id + '"]')
    if (!el) return
    const b = el.getBoundingClientRect(), a = host.current.getBoundingClientRect()
    const scale = Math.max(1, pose.scale)
    move({scale, x: a.width / 2 - (b.left + b.width / 2 - a.left - pose.x) * scale / pose.scale,
      y: a.height / 2 - (b.top + b.height / 2 - a.top - pose.y) * scale / pose.scale})
  }, [focus])
  return {host, surface, drag, pose, move, fit, zoom, size}
}

function Canvas({view, selected, select, direction, enter, focus}) {
  const {host, surface, drag, pose, move, fit, zoom, size} = useViewport(view, focus)
  const [hover, setHover] = useState('')
  function inspectPort(e) {
    const port = e.target.closest('[data-port]')
    setHover(port?.querySelector('title')?.textContent || '')
  }
  useLayoutEffect(() => highlight(surface.current, view, selected, direction), [selected, direction, view])
  function down(e) {
    if (e.button !== 0 || drag.current) return
    drag.current = {x: e.clientX, y: e.clientY, id: e.pointerId, pose, selection: target(e.target)}
    if (e.currentTarget.hasPointerCapture?.(e.pointerId) === false && e.isTrusted)
      e.currentTarget.setPointerCapture(e.pointerId)
  }
  function pan(e) {
    const d = drag.current
    if (!d || e.pointerId !== d.id) return
    const dx = e.clientX - d.x, dy = e.clientY - d.y
    if (!d.moved && Math.abs(dx) + Math.abs(dy) < 4) return
    d.moved = true
    move({...d.pose, x: d.pose.x + dx, y: d.pose.y + dy})
  }
  function up(e) {
    const d = drag.current
    if (!d || e.pointerId !== d.id) return
    drag.current = null
    if (!d.moved) select(d.selection)
  }
  function activate(selection) {
    const id = view.nodes[selection?.node]?.child
    if (id != null) enter(id)
    else select(selection)
  }
  return h(React.Fragment, null,
    h('div', {style: row},
      button('−', 'Zoom out', () => zoom(0.8)),
      h('span', {style: {minWidth: 45, textAlign: 'center'}}, Math.round(pose.scale * 100) + '%'),
      button('+', 'Zoom in', () => zoom(1.25)), button('Fit', 'Fit diagram', () => fit()),
      h('span', {style: {marginLeft: 'auto', opacity: .8}}, view.nodes.length + ' symbols · ' + view.wires.length + ' wires')),
    h('div', {ref: host, 'aria-label': 'Schematic', style: {position: 'relative', overflow: 'hidden',
      height: Math.max(230, Math.min(470, size.height * 1.15)), cursor: 'grab', touchAction: 'none',
      userSelect: 'none', borderBottom: line},
      onPointerOver: inspectPort, onPointerLeave: () => setHover(''),
      onPointerDown: down, onPointerMove: pan, onPointerUp: up, onPointerCancel: () => {drag.current = null},
      onDoubleClick: e => activate(target(document.elementFromPoint(e.clientX, e.clientY) || e.target)),
      onKeyDown: e => {
        if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); activate(target(e.target)) }
        if (e.key === 'Escape') select(null)
      }},
      hover && h('div', {role: 'tooltip', style: {...field, position: 'absolute', top: 3, left: 4,
        background: paper, zIndex: 2, pointerEvents: 'none', fontFamily: mono, overflowWrap: 'anywhere'}}, hover),
      h('div', {ref: surface, style: {position: 'absolute', top: 0, left: 0, transformOrigin: '0 0',
        transform: 'translate(' + pose.x + 'px,' + pose.y + 'px) scale(' + pose.scale + ')'}})))
}

// Inspection remains available for computed designs that have no editor location.
function Inspector({view, selected, jump, editor, enter, report}) {
  if (!selected) return h('div', {style: row}, 'Select a gate or wire. Drag to pan, scroll to zoom.')
  const wire = view.wires[selected.wire]
  if (wire) return h('div', {style: row},
    h('strong', null, 'Wire ' + wire.net), wire.label,
    button('Driver', 'Select driving gate', () => jump(wire.driver)),
    button('Load', 'Select receiving gate', () => jump(wire.sink)))
  const n = view.nodes[selected.node]
  async function reveal() {
    try { await editor.revealLocation(n.location) }
    catch (e) { report('Cannot reveal source. ' + message(e)) }
  }
  return h('div', {style: {...row, overflowWrap: 'anywhere'}},
    h('strong', null, n.title),
    h('span', {style: {fontFamily: mono}}, n.path),
    n.detail && n.detail !== n.title && h('span', null, n.detail),
    n.kept && h('strong', {style: {color: 'var(--lv-keep)'}}, 'KEEP'),
    n.change && h('strong', null, n.change),
    n.child != null && button('Open module', 'Open selected instance', () => enter(n.child)),
    n.location && editor && button('Source', 'Reveal VHDL source', reveal),
    h('div', {style: {flexBasis: '100%', minWidth: 0}},
      h('select', {'aria-label': 'Connected wires', style: {...field, width: '100%'}, value: '',
        onChange: e => e.target.value && jump(null, Number(e.target.value))},
        h('option', {value: ''}, 'Connected wires'),
        view.wires.map((edge, i) => {
          if (edge.driver !== selected.node && edge.sink !== selected.node) return null
          const input = edge.sink === selected.node
          const peer = view.nodes[input ? edge.driver : edge.sink]
          return h('option', {key: i, value: i},
            (input ? 'In · ' : 'Out · ') + edge.net + ' · ' + edge.label + ' · ' + peer.path)
        }))))
}

function Workspace({view, editor, enter, report}) {
  const [selected, select] = useState(null)
  const [direction, setDirection] = useState('none')
  const [query, search] = useState('')
  const [focus, center] = useState(null)
  function jump(id, wire) {
    select(id == null ? {wire} : {node: id})
    if (id != null) center({id})
  }
  const matches = useMemo(() => view.nodes.map((n, i) => {
    const name = [n.title, n.path, n.kept ? 'KEEP' : '', n.change].join(' ').trim()
    return name.toLowerCase().includes(query.toLowerCase()) ? {name, i} : null
  }).filter(Boolean), [query, view])
  function toggle(value) { setDirection(direction === value ? 'none' : value) }
  return h(React.Fragment, null,
    h('div', {style: row},
      h('input', {type: 'search', placeholder: 'Find signal or gate', 'aria-label': 'Find signal or gate',
        value: query, style: {...field, flex: '1 1 130px'}, onChange: e => search(e.target.value),
        onKeyDown: e => { if (e.key === 'Enter' && matches.length) jump(matches[0].i) }}),
      h('select', {'aria-label': 'Select symbol', value: selected?.node ?? '', style: {...field, flex: '2 1 145px'},
        onChange: e => e.target.value ? jump(Number(e.target.value)) : select(null)},
        h('option', {value: ''}, matches.length + ' matches'),
        matches.map(({name, i}) => h('option', {key: i, value: i}, name)))),
    h(Canvas, {view, selected, select, direction, enter, focus}),
    h('div', {style: row},
      button('Fan-in', 'Trace fan-in', () => toggle('in'), !selected, direction === 'in'),
      button('Fan-out', 'Trace fan-out', () => toggle('out'), !selected, direction === 'out'),
      button('Clear', 'Clear selection', () => { select(null); setDirection('none') }, !selected)),
    h(Inspector, {view, selected, jump, editor, enter, report}))
}

function ExportBar({save, sheet, report}) {
  const [stem, setStem] = useState('')
  const [busy, setBusy] = useState(false)
  const name = sheet.path.replace(/[^A-Za-z0-9_-]/g, '_') || 'netlist'
  async function submit() {
    setBusy(true)
    try { report('Saved ' + await save(stem || name)) }
    catch (e) { report(message(e)) }
    finally { setBusy(false) }
  }
  return h('div', {style: row},
    h('input', {style: {...field, flex: '1 1 120px'}, 'aria-label': 'SVG filename',
      onChange: e => setStem(e.target.value), placeholder: name, value: stem}),
    button('Save SVG', 'Save complete module beside this Lean file', submit, busy))
}

function NetlistView({entries, stats, optimized, editor, load, save}) {
  const [id, setId] = useState(entries[0].id)
  const [opt, setOpt] = useState(optimized)
  const [notice, report] = useState('')
  const [current, update] = useState(null)
  const [error, fail] = useState('')
  const sheet = entries.find(e => e.id === id)
  const key = id + '/' + opt
  useEffect(() => {
    let active = true
    fail('')
    report('')
    load(id, opt).then(view => { if (active) update({key, view}) },
      e => { if (active) fail(message(e)) })
    return () => { active = false }
  }, [key])
  return h('div', {style: theme, 'aria-label': 'Logical netlist'},
    h('div', {style: row},
      button('↑ Parent', 'Parent module', () => setId(sheet.parent), sheet.parent == null),
      h('select', {'aria-label': 'Module hierarchy', value: id, onChange: e => setId(Number(e.target.value)),
        style: {...field, flex: '1 1 170px', fontFamily: mono}},
        entries.map(e => h('option', {key: e.id, value: e.id},
          e.path + ' · ' + e.entity + (e.kept ? ' · KEEP' : ''))))),
    h('div', {style: row},
      button('Original', 'Show original logic', () => setOpt(false), false, !opt),
      button('Optimized', 'Show optimized logic', () => setOpt(true), false, opt),
      h('span', {title: 'Equations across all instances before and after optimization'},
        stats.original + ' → ' + stats.retained + ' equations'),
      h('span', {style: {color: 'var(--lv-keep)'}}, stats.protectedGates + ' kept')),
    error ? h('div', {role: 'alert', style: row}, error)
      : current?.key === key ? h(Workspace, {key: 'graph/' + key, view: current.view, editor, enter: setId, report})
      : h('div', {style: row}, 'Drawing module…'),
    h(ExportBar, {key: 'save/' + key, sheet, report, save: stem => save(id, opt, stem)}),
    notice && h('div', {role: 'status', style: {...row, overflowWrap: 'anywhere'}}, notice))
}
"###

/-- Bind editor navigation and the two server requests to one command. -/
def viewerScript : String := r###"
import { EditorContext, useRpcSession } from '@leanprover/infoview'
import * as React from 'react'
"### ++ viewerCore ++ r###"
export default function Netlist({entries, stats, optimized, source}) {
  const editor = React.useContext(EditorContext)
  const rpc = useRpcSession()
  const load = (id, optimized) => rpc.call('LeanVHDL.Widgets.Netlist.loadSheet', {source, id, optimized})
  const save = (id, optimized, stem) => rpc.call('LeanVHDL.Widgets.Netlist.saveSheet',
    {sheet: {source, id, optimized}, stem})
  return h(NetlistView, {key: JSON.stringify(source), entries, stats, optimized, editor, load, save})
}
"###

end LeanVHDL.Widgets.Netlist
