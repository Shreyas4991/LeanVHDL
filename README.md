# LeanVHDL

LeanVHDL embeds a subset of VHDL-2008 in Lean. It depends only on the Lean toolchain.
The [frontend](LeanVHDL/VHDLFrontEnd) parses source text and supports VHDL quotations.
The [resolved IR](LeanVHDL/ResolvedCore/README.md) represents declarations, typed
expressions, sequential behavior and [elaborated hierarchies](LeanVHDL/ResolvedCore/Semantic/Concurrent/README.md).
Analysis preserves signal transactions and delays. Event scheduling and waveform
simulation are outside the current implementation.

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
lake exe frontend_tests
lake exe resolved_core_tests
lake exe semantic_tests
lake exe behavior_tests
lake exe concurrent_tests
```

The [test fixtures](LeanVHDL/ResolvedCore/Tests/Fixtures.lean) are self-contained.
See the [validation commands](LeanVHDL/ResolvedCore/README.md#validation-and-next-stage)
for optional differential checks with GHDL.

Extracted from CircleanN. Licensed under [GPL-3.0-only](LICENSE).
