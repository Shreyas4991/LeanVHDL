#!/usr/bin/env bash
# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: LeanVHDL Contributors
# SPDX-License-Identifier: GPL-3.0-only

# Pass the site build directory for the two pinned React runtime files.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$1"/{react.js,react-dom.js} "$tmp/"
case "$(uname)" in
  Darwin) ext=dylib ;;
  Linux) ext=so ;;
  *) echo 'Expected a Linux or macOS build.' >&2; exit 1 ;;
esac
lake env lean --load-dynlib=".lake/build/lib/libLeanVHDL_LeanVHDL.$ext" \
  --run tools/NetlistPreview.lean "$tmp/preview.js"
cp tools/netlist-test.html "$tmp/index.html"
"${CHROME:-google-chrome}" --headless --disable-gpu --disable-background-networking \
  --user-data-dir="$tmp/profile" --virtual-time-budget=6000 --window-size=760,800 \
  --dump-dom "file://$tmp/index.html" > "$tmp/result.html"
if ! grep -q '<body data-test="passed">' "$tmp/result.html"; then
  grep -o '<body[^>]*>' "$tmp/result.html" >&2 || true
  exit 1
fi
echo 'Netlist selection, navigation, comparison, viewport and SVG requests passed.'
