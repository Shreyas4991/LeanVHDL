<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only
-->

# LeanVHDL

LeanVHDL embeds a subset of VHDL-2008 in Lean.
The [frontend](LeanVHDL/VHDLFrontEnd) parses source text and supports VHDL quotations.
The [resolved IR](LeanVHDL/ResolvedCore/README.md) represents declarations, typed
expressions, sequential behavior and [elaborated hierarchies](LeanVHDL/ResolvedCore/Semantic/Concurrent/README.md).
Analysis preserves signal transactions and delays. Event scheduling and waveform
simulation are outside the current implementation.

The [standard library](LeanVHDL/Standard/README.md) provides the existing
STANDARD and IEEE logic implementation. The [circuit IR](LeanVHDL/CircuitIR/README.md)
and [netlist generator](LeanVHDL/CircuitIR/Netlist/README.md) convert supported
designs to typed circuits. The circuit semantics use Mathlib for dense time.
Parsing and standard library analysis can be imported separately.

## Using the library

Add the following to a sibling project's `lakefile.toml` and run `lake update LeanVHDL`.

```toml
[[require]]
name = "LeanVHDL"
path = "../LeanVHDL"
```

```lean
import LeanVHDL

open LeanVHDL

vhdl source where
entity inverter is port (x : in bit; y : out bit); end;
architecture rtl of inverter is begin y <= not x; end;
end vhdl

def design := ResolvedCore.Semantic.Concurrent.elaborateFiles
  [{name := "inverter.vhd", tree := source}] {entity := "inverter"}
```

## Building and testing

```sh
lake build
lake test
```

`lake test` runs all six native suites, including on cached builds. The
[LeanVHDLTest](LeanVHDLTest.lean) library exposes `LeanVHDLTest.run` for Lean
callers. Run an individual suite with its standalone driver.

```sh
lake exe frontend_tests
lake exe resolved_core_tests
lake exe semantic_tests
lake exe behavior_tests
lake exe concurrent_tests
lake exe netlist_tests
```

To also parse the installed VHDL-2008 standard library sources and verify exact
source reconstruction, run `lake test -- --stdlib`. This discovers the source
root via `ghdl --disp-config`. Alternatively, pass `lake test -- --stdlib PATH`
where `PATH` contains both `std/v08` and `ieee2008`. The test reads UTF-8 with a
Latin-1 fallback and compares the reconstructed text after decoding. Type checking
and execution of these packages remain separate milestones.

The [test fixtures](LeanVHDL/ResolvedCore/Tests/Fixtures.lean) are self-contained.
See the [validation commands](LeanVHDL/ResolvedCore/README.md#validation-and-next-stage)
for optional differential checks with GHDL. Run `python3 LeanVHDL/CircuitIR/Netlist/Ghdl.py` for settled netlist outputs.

Extracted from CircleanN. Licensed under [GPL-3.0-only](LICENSE).
