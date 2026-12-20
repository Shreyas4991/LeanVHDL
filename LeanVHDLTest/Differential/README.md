<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only
-->

# Optional GHDL comparisons

The Lean comparison runner checks LeanVHDL against a separate VHDL-2008
implementation. It requires `ghdl` on PATH. The default build and `lake test`
are independent of GHDL.

Run all five suites from the repository root with

```sh
lake exe ghdl_tests
```

The runner prints the GHDL version and exits with a nonzero status on failure.
Lake also builds the `leanvhdl` CLI used for netlist comparisons. The
[driver](../../TestDrivers/Ghdl.lean) accepts a suite name to run a single group.

| Command | Compared results |
| --- | --- |
| [`lake exe ghdl_tests scalar`](Scalar.lean) | IEEE 1164 truth tables and driver resolution |
| [`lake exe ghdl_tests semantic`](Declarations.lean) | Acceptance of declaration fixtures |
| [`lake exe ghdl_tests behavior`](Behavior.lean) | Acceptance of process and subprogram fixtures |
| [`lake exe ghdl_tests concurrent`](Hierarchy.lean) | Acceptance, entity, generate and visible process counts |
| [`lake exe ghdl_tests netlist`](Netlist.lean) | Settled output vectors from `leanvhdl eval` and a VHDL testbench |

To narrow the [hierarchy fixtures](HierarchyCases.lean), supply a case-sensitive
substring of a fixture label. By default the runner checks four cases at a time. A filter
matching no cases fails the run.

```sh
lake exe ghdl_tests concurrent --filter "configuration" --jobs 2
```

Each design gets an isolated temporary WORK library. The [process runner](Ghdl.lean)
limits each invocation to 30 seconds for analysis and hierarchy checks, or
60 seconds for the scalar and netlist suites. The Lean analyzer must reach the
expected stage. Only explicitly marked syntax errors can pass by failing to parse.

The netlist suite checks all 38 binary input cases across 15 designs. A VHDL
testbench samples each output ten nanoseconds after applying a vector.
The test compares settled values only.

## Concurrent comparison rules

The concurrent suite checks the language rules independently where GHDL 6.0.0
has the following known limitations.

- No parser support for explicit `inertial` port actuals (6.5.7.3).
- Acceptance of out-of-range generate configurations (3.4.2).
- Acceptance of a null waveform in a concurrent assignment (11.6).
- Missing multiple-source errors for undriven or unbound output ports connected
  to one unresolved actual (6.4.2.3).
- An LLVM linker failure for a direct instance naming a later architecture in
  the same source file after its entity has been analyzed (11.7.1).

These exceptions are narrow and inspect the observed result. Unrelated GHDL
failures remain failures. The tree printer's null-generate placeholder is not
counted as an elaborated block (14.5.3), and implicit input-expression processes
are excluded from visible-process comparisons. Native tests check those implicit
processes explicitly.

The rule references are to [IEEE Std 1076-2008](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf),
particularly 3.4, 6.5.7, 7.3, 10.2, 11.2–11.8 and 14.3–14.5.
GHDL itself documents [partial VHDL-2008 support](https://ghdl.github.io/ghdl/using/ImplementationOfVHDL.html).
These comparisons cover only the rules exercised by the fixtures.
