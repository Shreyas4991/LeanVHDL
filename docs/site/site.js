/*
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
*/
'use strict'

const {examples, WaveformView} = window.LeanVHDL
const examplesRoot = 'https://github.com/Shreyas4991/LeanVHDL/blob/main/LeanVHDLTest/Examples/LeanFiles/'
const root = ReactDOM.createRoot(document.querySelector('#wave'))
const hints = {
  clock: 'The rising edges at 5 ns and 15 ns are one clock period apart. Drag between them to measure the 10 ns interval.',
  register: 'At 5 ns the register samples d. The output q changes one delta cycle later, at the same simulation time.',
  counter: 'At 35 ns the count wraps from 3 to 0. The carry signal stays high until the next rising edge at 45 ns.',
  delay: 'The first input pulse lasts 4 ns. The transport assignment reproduces it at 6 ns, while the 5 ns inertial delay suppresses it.'
}
let selected
let revision = 0

// Highlight the example text without inserting source as HTML.
function showSource(text) {
  const pattern = /(#trace_vhdl|\b(?:import|set_option|false|vhdl|where)\b)|(\b(?:entity|is|end|architecture|of|signal|begin|not|after|process|if|then|else|variable|procedure|inout|range|to|downto|mod|transport|library|use)\b)|('[^']'|"[^"]*"|\b\d+\b)|./g
  const lines = text.split('\n').map(line => {
    const row = document.createElement('span')
    row.className = 'line'
    for (const [token, lean, keyword, literal] of line.matchAll(pattern)) {
      if (!lean && !keyword && !literal) {
        row.append(token)
        continue
      }
      const span = document.createElement('span')
      span.className = lean ? 'lean' : keyword ? 'keyword' : 'literal'
      span.textContent = token
      row.append(span)
    }
    return row
  })
  const code = document.querySelector('#code')
  code.replaceChildren(...lines)
  code.parentElement.scrollTo(0, 0)
}

// Save the exact bytes produced by Lean, independently of the visible rows.
async function download(example, stem, format) {
  if (!/^[a-zA-Z0-9_-]+$/.test(stem)) throw Error('Use letters, digits, underscores or hyphens.')
  const response = await fetch(example.name + '.' + format)
  if (!response.ok) throw Error('The trace could not be downloaded.')
  const link = document.createElement('a')
  link.download = stem + '.' + format
  link.href = URL.createObjectURL(await response.blob())
  link.click()
  setTimeout(() => URL.revokeObjectURL(link.href), 30000)
  return 'Downloaded ' + link.download
}

function renderWave(example) {
  root.render(React.createElement(WaveformView, {
    key: ++revision, wave: example.wave, destination: 'Download name without extension',
    saveTrace: (stem, format) => download(example, stem, format)
  }))
}

function select(example) {
  selected = example
  for (const button of document.querySelectorAll('#choices button')) {
    button.setAttribute('aria-pressed', String(button.value === example.name))
  }
  const link = document.querySelector('#filename')
  link.href = examplesRoot + example.file
  link.textContent = example.file.split('/').pop() + ' ↗'
  const local = document.querySelector('#local-file')
  local.href = link.href
  local.textContent = example.file
  document.querySelector('#hint').textContent = hints[example.name]
  showSource(example.code)
  renderWave(example)
}

for (const example of examples) {
  const button = document.createElement('button')
  button.type = 'button'
  button.textContent = example.name[0].toUpperCase() + example.name.slice(1)
  button.value = example.name
  button.onclick = () => select(example)
  document.querySelector('#choices').append(button)
}
select(examples[0])
document.querySelector('#reset').onclick = () => renderWave(selected)

for (const button of document.querySelectorAll('.copy')) {
  const original = button.textContent
  let timer
  button.onclick = async () => {
    const isCode = button.dataset.copy === 'code'
    const text = isCode ? selected.code : document.querySelector('#commands').textContent
    try {
      await navigator.clipboard.writeText(text)
      button.textContent = 'Copied'
    } catch {
      const range = document.createRange()
      range.selectNodeContents(document.getElementById(button.dataset.copy))
      window.getSelection().removeAllRanges()
      window.getSelection().addRange(range)
      button.textContent = 'Selected'
    }
    clearTimeout(timer)
    timer = setTimeout(() => { button.textContent = original }, 1500)
  }
}
