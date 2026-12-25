#!/usr/bin/env bash
# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: LeanVHDL Contributors
# SPDX-License-Identifier: GPL-3.0-only

# Build the optional provider outside the library and run its integration tests.
set -euo pipefail
umask 077
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
case "$(uname)" in
  Darwin) ext=dylib; link=(-dynamiclib -undefined dynamic_lookup) ;;
  Linux) ext=so; link=(-shared) ;;
  *) echo 'Expected a Linux or macOS build.' >&2; exit 1 ;;
esac
pkg-config --atleast-version=3.0 libcrypto
read -r -a cflags <<< "$(pkg-config --cflags libcrypto)"
read -r -a libs <<< "$(pkg-config --libs libcrypto)"
out=.lake/protect
mkdir -p "$out/tools/protect"
lake --wfail build LeanVHDL:shared
lake env lean -DwarningAsError=true -c "$out/OpenSSL.c" \
  -o "$out/tools/protect/OpenSSL.olean" tools/protect/OpenSSL.lean
include="$(lean --print-prefix)/include"
cc -std=c11 -O1 -fPIC -Wall -Wextra -Werror -isystem "$include" "${cflags[@]}" \
  -c tools/protect/evp.c -o "$out/evp.o"
cc -std=c11 -O1 -fPIC "${link[@]}" -isystem "$include" "$out/OpenSSL.c" \
  "$out/evp.o" -o "$out/provider.$ext" "${libs[@]}"
lake env sh -c 'export LEAN_PATH=".lake/protect:$LEAN_PATH"; exec lean "$@"' sh \
  --load-dynlib=".lake/build/lib/libLeanVHDL_LeanVHDL.$ext" \
  --load-dynlib="$out/provider.$ext" -DwarningAsError=true --run tools/protect/Test.lean
