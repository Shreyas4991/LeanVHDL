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
  const check = (condition, message) => {
    if (!condition) throw Error(message)
  }
  try {
    await wait()
    click('5 ns')
    await wait()
    click('15 ns', true)
    await wait()
    check(document.querySelector('[aria-label="Cursor interval"]').textContent === 'Δt 10 ns',
      'incorrect clock period')
    click('Show all delta cycles')
    await wait()
    check(document.querySelector('#wave').textContent.includes('Update order'), 'delta expansion')
    for (const example of window.LeanVHDL.examples) {
      document.querySelector('button[value="' + example.name + '"]').click()
      await wait()
      const wave = document.querySelector('#wave').textContent
      check(example.wave.rows.every(row => wave.includes(row.path)), 'missing ' + example.name)
      check(document.querySelector('#code').textContent.includes('#trace_vhdl'), 'missing code')
    }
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
echo "Website examples, clock measurement and delta expansion passed."
