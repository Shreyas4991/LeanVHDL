#!/usr/bin/env bash
# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: LeanVHDL Contributors
# SPDX-License-Identifier: GPL-3.0-only

# Run from the repository root after lake test. Only this directory is published.
set -euo pipefail
out=${1:?expected a new output directory}
mkdir "$out"
cp docs/site/{index.html,site.css,site.js,mark.svg} "$out/"

# Cache only the pinned browser runtime. The published page has no CDN dependency.
vendor=${2:-"$out"}
if [[ "$vendor" == "$out" ]]; then
  base=https://cdn.jsdelivr.net/npm
  curl -fsSL --retry 3 "$base/react@18.3.1/umd/react.production.min.js" -o "$out/react.js"
  curl -fsSL --retry 3 "$base/react-dom@18.3.1/umd/react-dom.production.min.js" -o "$out/react-dom.js"
  curl -fsSL --retry 3 "$base/react@18.3.1/LICENSE" -o "$out/react-LICENSE.txt"
else
  cp "$vendor"/{react.js,react-dom.js,react-LICENSE.txt} "$out/"
fi
(
  cd "$out"
  shasum -a 256 -c <<'CHECKSUMS'
d949f1c3687aedadcedac85261865f29b17cd273997e7f6b2bfc53b2f9d4c4dd  react.js
35f4f974f4b2bcd44da73963347f8952e341f83909e4498227d4e26b98f66f0d  react-dom.js
52412d7bc7ce4157ea628bbaacb8829e0a9cb3c58f57f99176126bc8cf2bfc85  react-LICENSE.txt
CHECKSUMS
)
lake env lean --run tools/BuildSite.lean "$out"
