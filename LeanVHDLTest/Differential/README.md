<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Optional GHDL comparisons

The Lean comparison runner checks LeanVHDL against a separate VHDL-2008
implementation. It requires `ghdl` on PATH. The default build and `lake test`
are independent of GHDL.

See [Running the optional comparisons](../../ImplementationNotes.md#optional-ghdl-comparisons)
for commands, fixture filters and the GitHub workflow. Lake builds the
`leanvhdl` CLI used for netlist comparisons alongside the [driver](../../TestDrivers/Ghdl.lean).

## How the runner checks a design

Each design gets an isolated temporary WORK library. The [process runner](Ghdl.lean)
limits each invocation to 30 seconds for analysis and hierarchy checks, or
60 seconds for the scalar and netlist suites. The Lean analyzer must reach the
expected stage. Only explicitly marked syntax errors can pass by failing to parse.

The netlist suite checks all 38 binary input cases across 15 designs. A VHDL
testbench samples each output ten nanoseconds after applying a vector.
The test compares settled values only.

## Concurrent comparison rules

The [VHDL-2008 and GHDL comparison](../../VHDL2008StandardVsGHDL.md#analysis-and-elaboration)
lists the eight fixtures checked independently against the language rules,
the behavior observed in GHDL 6.0.0 and the decision for each fixture.

These exceptions are narrow and inspect the observed result. Unrelated GHDL
failures remain failures. The tree printer's null-generate placeholder is not
counted as an elaborated block (14.5.3), and implicit input-expression processes
are excluded from visible-process comparisons. Native tests check those implicit
processes explicitly.

The rule references are to [IEEE Std 1076-2008](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf),
particularly 3.4, 6.5.7, 7.3, 10.2, 11.2–11.8 and 14.3–14.5.
GHDL itself documents [partial VHDL-2008 support](https://ghdl.github.io/ghdl/using/ImplementationOfVHDL.html).
These comparisons cover only the rules exercised by the fixtures.
