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

The [standard library](LeanVHDL/Standard/README.md) includes the VHDL-2008
[STD](LeanVHDL/Standard/VHDL2008/STD) and [IEEE](LeanVHDL/Standard/VHDL2008/IEEE)
sources as Lean quotations, together with Lean implementations of the supported
operations. The [circuit IR](LeanVHDL/CircuitIR/README.md)
and [netlist generator](LeanVHDL/CircuitIR/Netlist/README.md) convert supported
designs to typed circuits. The circuit semantics use Mathlib for dense time.
Import `LeanVHDL.Standard.Sources` to access the quoted designs directly.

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

### Including an existing VHDL file

Use `#include_vhdl counter.vhdl` to define `counter` in the current Lean
namespace. The file is read relative to the enclosing Lean module. The result
is a `CST.Tree`, just like a `vhdl counter where` block. The command preserves
all design units in the file. Selecting a top entity is a separate step.

Quote paths containing directories or spaces. Use `as` to choose a different
Lean name. For example, in a Lean file at the project root you can evaluate
the [half adder](examples/half_adder.vhd) with both inputs high.

```lean
import LeanVHDL

open LeanVHDL.CircuitIR.Netlist

#include_vhdl "examples/half_adder.vhd" as dut

#eval show Except String String from do
  let design ← (compileFiles [{name := "half_adder.vhd", tree := dut}]
    {entity := "half_adder"}).mapError reprStr
  design.program.evalBits "11"
```

This returns `Except.ok "01"`. The command embeds the design at elaboration
time. For incremental builds, declare the external file as an `input_file`
and add it to the importing library’s `needs` in `lakefile.toml`. See
[the test library configuration](lakefile.toml) for an example.

## Running a VHDL file

LeanVHDL builds, evaluates designs and runs its regression suite without GHDL.
Try the [half adder](examples/half_adder.vhd) with both inputs high.

```sh
lake build
lake exe leanvhdl eval half_adder 11 examples/half_adder.vhd
```

The result is `01` because the sum is low and the carry is high.
Use `leanvhdl eval TOP BITS FILE [FILE ...]` with the files in analysis order.
The command loads them into WORK, elaborates the top and prints the settled
outputs in flattened port order. Each input bit must be `0` or `1`. Pass
`''` for a design without inputs.

This command supports the [combinational subset](LeanVHDL/CircuitIR/Netlist/README.md).
It does not schedule events, execute clocked testbenches or produce waveforms.
Errors go to standard error and return a nonzero exit status.

## Building and testing

```sh
lake build
lake test
```

[Native CI](.github/workflows/ci.yml) runs both commands on pushes and pull
requests using the version in [lean-toolchain](lean-toolchain). It caches
Lake build artifacts and uses the committed [dependency manifest](lake-manifest.json).

`lake test` runs all six native suites and parses and reconstructs every bundled
library source, including on cached builds. The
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

To check an additional source tree, run `lake test -- --stdlib PATH`, where
`PATH` contains both `std/v08` and `ieee2008`. The original `--stdlib` flag
without a path runs the default suite.

Run the [optional GHDL comparisons](LeanVHDLTest/Differential/README.md) with
`lake exe ghdl_tests`. The five suites are written in Lean and require GHDL
only when invoked. Use `lake exe ghdl_tests behavior` to run a single suite.
To run all five suites on GitHub, select **Actions → GHDL comparisons → Run workflow**.
This [manual workflow](.github/workflows/ghdl.yml) installs GHDL 6.0.0 separately.

Extracted from CircleanN. LeanVHDL is licensed under [GPL-3.0-only](LICENSE).
See [source provenance and licenses](LeanVHDL/Standard/README.md#source-provenance-and-licenses)
for the bundled VHDL files.
