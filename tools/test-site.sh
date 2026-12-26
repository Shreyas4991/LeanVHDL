#!/usr/bin/env bash
# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: LeanVHDL Contributors
# SPDX-License-Identifier: GPL-3.0-only

# Exercise the published widget with the pinned React runtime, outside the Infoview.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$1" "$tmp/site"
cat >> "$tmp/site/index.html" <<'HTML'
<script>
window.addEventListener('load', async () => {
  const wait = () => new Promise(resolve => setTimeout(resolve, 100))
  const click = (name, shiftKey = false) => {
    const button = document.querySelector('[aria-label="' + name + '"]')
    button.dispatchEvent(new MouseEvent('click', {shiftKey, bubbles: true}))
  }
  const interval = () => document.querySelector('[aria-label="Cursor interval"]')?.textContent
  // Use the rendered coordinates, including when the pointer lies between ruler labels.
  const drag = async (target, from, to) => {
    const box = target.getBoundingClientRect()
    const pointer = (type, fraction) => target.dispatchEvent(new PointerEvent(type, {
      bubbles: true, isPrimary: true, pointerId: 1, pointerType: 'mouse',
      clientX: box.left + fraction * box.width
    }))
    pointer('pointerdown', from)
    pointer('pointermove', to)
    await wait()
    pointer('pointerup', to)
    target.dispatchEvent(new MouseEvent('click', {
      bubbles: true, detail: 1, clientX: box.left + to * box.width
    }))
    await wait()
  }
  const check = (condition, message) => {
    if (!condition) throw Error(message)
  }
  try {
    const comparisons = document.querySelectorAll('#results tbody tr')
    check(comparisons.length > 0, 'missing GHDL comparisons')
    for (const row of comparisons) {
      const counts = Array.from(row.querySelectorAll('td'), cell => Number(cell.textContent))
      check(counts.length === 4 && counts.every(Number.isSafeInteger), 'missing comparison counts')
      const [total, same, different, crashes] = counts
      check(total === same + different && crashes <= different, 'inconsistent comparison counts')
    }
    await wait()
    click('5 ns')
    await wait()
    click('15 ns', true)
    await wait()
    check(interval() === 'Δt 10 ns', 'incorrect clock period')
    click('Remove cursor B')
    await wait()
    check(!interval(), 'interval still visible after clearing B')
    await drag(document.querySelector('#wave svg'), 0.75, 0.25)
    check(interval() === 'Δt 10 ns', 'reverse drag on clock')
    click('Next instant')
    await wait()
    check(interval() === 'Δt 5 ns', 'step active endpoint')
    click('Show all delta cycles')
    await wait()
    check(document.querySelector('#wave').textContent.includes('Update order'), 'delta expansion')
    const points = window.LeanVHDL.examples[0].wave.ticks
    const edge = points.findIndex(p => p.timeFs === '5000000')
    await drag(document.querySelector('#wave svg'), (edge + 0.5) / points.length,
      (edge + 1.5) / points.length)
    check(interval() === 'Δt 0 ns · 1 Δ', 'same-time delta interval')
    for (const example of window.LeanVHDL.examples) {
      document.querySelector('button[value="' + example.name + '"]').click()
      await wait()
      const wave = document.querySelector('#wave').textContent
      check(example.wave.rows.every(row => wave.includes(row.path)), 'missing ' + example.name)
      check(document.querySelector('#code').textContent.includes('#trace_vhdl'), 'missing code')
      if (example.name === 'counter') {
        const ruler = document.querySelector('#wave [data-point]').parentElement
        await drag(ruler, 0.7, 0.9)
        check(interval() === 'Δt 10 ns', 'counter carry pulse on ruler')
        const unit = document.querySelector('[aria-label="Time unit"]')
        unit.value = 'ps'
        unit.dispatchEvent(new Event('change', {bubbles: true}))
        await wait()
        check(interval() === 'Δt 10000 ps', 'interval after unit change')
      }
    }
    // Reproduce GenericOperator/Transition.lean at a narrow Infoview width.
    // Inspect the plot itself so the cursor readout cannot mask a missing label.
    const host = document.createElement('div')
    host.style.width = '460px'
    document.body.append(host)
    const wave = {...window.LeanVHDL.examples[0].wave,
      ticks: [{timeFs: '0', delta: 0}, {timeFs: '2000000', delta: 0}],
      rows: [{name: 'value', path: 'transition.value', hierarchy: ['transition'],
        binary: false, samples: [{tick: 0, value: '3'}, {tick: 1, value: '5'}]}]}
    const viewer = ReactDOM.createRoot(host)
    viewer.render(React.createElement(window.LeanVHDL.WaveformView, {wave}))
    await wait()
    const plot = host.querySelector('svg').parentElement
    for (const value of ['3', '5']) {
      const label = [...plot.querySelectorAll('span')].find(el => el.textContent === value)
      check(label && label.clientWidth > 0 && label.scrollWidth <= label.clientWidth,
        'missing or clipped integer ' + value)
    }
    await drag(plot, 0, 1)
    check(host.querySelector('[aria-label="Cursor interval"]')?.textContent === 'Δt 2 ns',
      'last value changed the measured duration')
    check(host.querySelector('strong[title="3 / 5"]'), 'incorrect endpoint values')
    viewer.unmount()
    host.remove()
    document.body.dataset.test = 'passed'
  } catch (error) {
    document.body.dataset.test = error.message
  }
})
</script>
HTML
"${CHROME:-google-chrome}" --headless --disable-gpu --disable-background-networking \
  --user-data-dir="$tmp/profile" --virtual-time-budget=5000 --window-size=1280,920 \
  --dump-dom "file://$tmp/site/index.html" > "$tmp/result.html"
if ! grep -q '<body data-test="passed">' "$tmp/result.html"; then
  grep -o '<body[^>]*>' "$tmp/result.html" >&2 || true
  exit 1
fi
echo "Website comparison table, examples, clock measurement and delta expansion passed."
