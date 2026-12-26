<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Optional simulator comparisons

The standard comparisons require `ghdl` on PATH. The
[three-way runner](ThreeWay.lean) adds [NVC](Nvc.lean) to shared local
fixtures. Run `LEAN_NUM_THREADS=2 python3 tools/test_reports.py nvc --verify`
to check the [three-way tables](../../tests/NVC/README.md) and
[external simulator differences](../../tests/NVC/Differences.md).
The default build and `lake test` require neither external simulator.

See [Running the optional comparisons](../../ImplementationNotes.md#optional-ghdl-comparisons)
for commands, fixture filters and the GitHub workflow. Lake builds the
`leanvhdl` CLI used for netlist comparisons alongside the [driver](../../TestDrivers/Ghdl.lean).

The [upstream commands](Upstream/README.md) inventory external sources,
replay the Billowitch manifests and compare IEEE-SA numeric test cases.
They require local checkouts. Inventory commands also need a new TSV
path. `upstream ieee-unsigned`, `upstream ieee-fixed`, `upstream ieee-float` and `upstream ieee-math` check messages directly. The default comparison
suite never downloads or reads these files.

## How the runner checks a design

Each design gets an isolated temporary WORK library. The [process runner](Ghdl.lean)
limits each invocation to 30 seconds for analysis and hierarchy checks, or
60 seconds for scalar, numeric, audit, netlist and timed simulations. The Lean analyzer must reach the
expected stage. Only explicitly marked syntax errors can pass by failing to parse.

The netlist suite checks all 38 binary input cases across 15 designs. A VHDL
testbench samples each output ten nanoseconds after applying a vector.
The test compares settled values only.

Run [`lake exe ghdl_tests resolved`](Resolved.lean) for
[resolved circuits](../../LeanVHDL/CircuitIR/Resolved/README.md).
GHDL checks three simultaneous IEEE drivers, a transceiver with an
external driver, converted pads with two initial conditions and a pair
of child instances. A [nested reader](../CircuitIR/Synthesis/PortConversions.lean)
also sees the result of a direct and an inverted drive for every pair
of IEEE levels. The comparison prints the [known first-sample
difference](../../VHDL2008StandardVsGHDL.md#port-bounds-and-nested-generic-packages)
separately. Any other difference fails the run. Verilator checks binary
output samples during changes of ownership in flat and hierarchical RTL.
Install Verilator and a C++ compiler for these checks.

Run [`lake exe ghdl_tests synthesis`](Synthesis.lean) separately with GHDL,
Verilator and a C++ compiler. It verifies byte-identical CLI and Lean exports
for flat and optimized hierarchical Verilog, then executes each version in
a fresh directory with two build jobs. The flat testbench drives scalar
ports by position. The hierarchical testbench connects packed vectors
by name. The runner compares every output bit and sample count against CircuitIR and VHDL
simulation in Lean and GHDL. The [fixtures](../CircuitIR/Synthesis.lean)
exhaust the six input bits of the arithmetic circuit and the four input bits
of the decoder. Latches, the pipeline and the counter use ordered stimuli
covering transparency, hold, edge polarity, reset, feedback and wraparound.
The bank checks an asynchronous read against a registered read on a write
edge. The nested circuit has two distinct generic specializations. The word
test covers all 56 pairs of three-bit operands with a nonzero divisor.
Zero is excluded from that sweep because the IEEE package raises an
assertion. The native test checks the unknown result separately.
Three more exhaustive sweeps cover the 32 combinations for nested
arithmetic and variable shifts, 32 for the signed fixed-point quantizer,
and 16 for the function and procedure example. The last circuit also
checks nonzero ascending bounds and partially assigned temporaries.
The [process tests](../CircuitIR/Synthesis/Processes.lean) cover early
returns, copyback, persistent variables, simultaneous edges on independent
clocks, complementary latch phases, signed shift counts and fixed-point
division. The [memory tests](../CircuitIR/Synthesis/Memory.lean) include
two writes at the same address, a ROM, a three-state controller and a
sequencer. For the two controllers, the flat run uses binary state and
the optimized hierarchical run uses one-hot state. The original VHDL
is the same for both encodings.

Four circuits also run with selective flattening. The selections live in
[`Fixture.inlinePaths`](../CircuitIR/Synthesis/Hierarchy.lean), alongside
the structural assertions. The same chronological inputs drive all three
exports. Each row counts its stimuli once.

| Design | Samples | Inlined paths | What the comparison checks |
| --- | ---: | --- | --- |
| `nested` | 11 | `first`, `nested.second.u` | The first lane's child moves up and the second lane keeps its own register. |
| `register_pair` | 18 | `right_lane` | The two registers store different payloads. The ascending field connects by position. |
| `tiles` | 8 | `lanes(1).u` | Generated component labels, tied inputs and caller-side expressions survive module reuse. |
| `bridge` | 4 | `send` | A package signal carries both bits between siblings even after the driver moves up. |

The [optimization fixtures](../CircuitIR/Synthesis/Optimization.lean)
also run with optimized scalar top ports. `simplify_demo` checks a constant
product, swapped AND operands and an unreachable mux input. `taps` and
`sharing_demo` run a fourth time with `--dont-touch '*'`. The latter sweeps
all eight inputs. It checks same-module sharing, separate child instances,
a protected signal and an unused protected assignment. A [known GHDL
analysis crash](../../VHDL2008StandardVsGHDL.md#attribute-on-a-concurrent-assignment-label)
on the assignment label is reported separately from the eight control
samples. Every Verilog mode still uses the annotated source.

For `taps`, the structural assertions count
inverters and buffers, check the retained probe and reject conflicting
flatten requests. Identical settled samples alone would let a missing
inverter pair go undetected.

The [native schedule check](../CircuitIR/Synthesis/Partial.lean) exercises
both layouts with unknown inputs and storage outputs. It enumerates all
ternary assignments up through four bits, then uses 81 deterministic
patterns per wider design. These checks cover internal wires and storage
inputs separately from the binary samples counted by the external tools.

The [converted array association](../../VHDL2008StandardVsGHDL.md#output-conversion-on-an-inout-array-variable)
has a separate four-sample control. A known GHDL result must match
the entire recorded transcript. The control explicitly calls both
conversion functions and must agree on every sample.

Each sample follows one nanosecond of settling time. The runner allows 120
seconds per Verilator invocation. Only `latches` and `phases` request
LATCH suppression. The complementary feedback in `phases` additionally
requires UNOPTFLAT suppression. Only `register_pair` suppresses ASCRANGE
because its VHDL record explicitly declares `4 to 5`. This additional suite stays outside the default
GHDL command and its published totals.

## Composite and subprogram comparison rules

Use `lake exe ghdl_tests composites` to run only the array, record,
aggregate and subprogram cases. The [composite bounds cases](../Simulation/CompositeBounds.lean)
run with the record suite. The driver writes `.lake/test-results/composites.json`
after all four suites complete. A focused run leaves the full local
comparison snapshot untouched.

`lake exe ghdl_tests audit` also checks [arrays](../Simulation/Arrays.lean),
[records](../Simulation/Records.lean), [aggregates](../Simulation/Aggregates.lean),
[composite signals](../Simulation/Signals.lean),
[guarded signals](../Simulation/Guards.lean),
[force and release](../Simulation/Force.lean),
[generic instances](../Simulation/Generics.lean) and
[subprogram calls and effects](../Simulation/Subprograms.lean).
The [comparison checker](Composite.lean) distinguishes ordinary
diagnostics from [guarded signal failures](../../VHDL2008StandardVsGHDL.md#guarded-signals-and-disconnection).
It checks the compiler version, the stage and the observed failure.
For an abort it runs the generated executable directly to verify the signal.
The [generic package ledger](../../VHDL2008StandardVsGHDL.md#generic-instances-and-package-bodies)
explains the version-specific failures in sixteen fixtures. Successful compilation always
requires the ordinary reference checks.
The native checks require the intended diagnostic at analysis, elaboration
or execution. Successful benches must reach their final report. The runner
records three [GHDL 6.0.0 aggregate translation failures](../../VHDL2008StandardVsGHDL.md#array-aggregates-and-assignment-targets)
separately. It also checks the [explicit inertial input](../../VHDL2008StandardVsGHDL.md#composite-signals-and-ports)
parser diagnostic for `parts-port`. The equivalent `expr-port` control
uses an input expression accepted by both tools. If GHDL compiles the
exceptional designs, the usual checks apply.

`lake exe ghdl_tests timed --filter "gray code"` compares both Gray code
outputs and the changing address with the VCD from the same quoted design.

The [array fixtures](../Simulation/Arrays.lean) check the bounds passed to
unconstrained formals after shifts and concatenation. Two statically null
operands expose a [GHDL 6.0.0 LLVM crash](../../VHDL2008StandardVsGHDL.md#local-arrays).
The driver requires successful semantic analysis for this case and a
successful simulation for the dynamic control.

## Fixed-point comparisons

Run `lake exe ghdl_tests fixed` to compare the
[fixed-point fixtures](../Standard/Fixed.lean) and generated designs.
[The driver](Fixed.lean) enumerates 1,002 operand pairs per signedness,
omitting zero divisors in the sweeps. Separate fixtures check zero divisors
and continued execution. The driver also varies scalar operand order,
guard count, rounding, overflow and all nine logic states. It compares
the time, kind, severity, order and text of every message. The
[selected-name exception](../../VHDL2008StandardVsGHDL.md#fixed-point-package-decisions)
requires a specific analysis diagnostic and a second run using `TO_SLV`.

## Floating-point comparisons

Run `lake exe ghdl_tests math` for the
[real and complex comparisons](Math.lean). The source uses explicit
accuracy bounds on elementary functions and exact comparisons for
integer samples, seeds and diagnostics. The one expected EXP severity
difference is checked separately against the
[standard](../../VHDL2008StandardVsGHDL.md#math-package-decisions).

Run `lake exe ghdl_tests float` for the
[direct comparison](Floating.lean). It checks every seven-bit operand pair,
including all NaN payloads, and compares all reports and assertions.
The unary and conversion sweeps also cover both signs of zero, all
rounding modes, short destination widths, subnormals and logic levels.
The [ten standalone benches](../Standard/Floating.lean) include a
binary128 quotient and a REAL value widened to the same format.
The recovery bench checks the unknown result after an unbounded literal,
the suffix left by a failed octal read and the exact diagnostic messages.
See the [package decisions](../../VHDL2008StandardVsGHDL.md#floating-point-package-decisions)
for examples where intermediate rounding is observable.

## Numeric comparison rules

Run `lake exe ghdl_tests audit` to compare the
[boundary regressions](../Standard/Conformance.lean) and
[operand sweeps](Audit.lean). The native expectations run first. A normal
match always passes. The runner recognizes complete, version-specific
output for the [documented differences](../../VHDL2008StandardVsGHDL.md#boundary-audit)
and reports the differing rows. An unrecognized result fails the run.
For each signed and unsigned logic sweep, two ordered matching operators
encounter 17 pairs containing a don't-care. The runner checks all 34
error reports before comparing the remaining diagnostics and records.

Run `lake exe ghdl_tests numeric` to compare the
[native benches](../Standard/Numeric.lean) with GHDL. The
[runner](Numeric.lean) compares 256 arithmetic records, mixed-width
reports, assertions, the signed accumulator and numeric TEXTIO. It checks
that both analyzers reject implicit signed/unsigned mixing. The DIVMOD
fixture runs to completion at the failure cutoff so the runner can compare
the three severity errors and their X results.

The runner compares warnings across analysis and simulation because GHDL
folds some literal conversions early. It discards only identical compiler
warning lines repeated by the second command. The two
[static association probes](../../VHDL2008StandardVsGHDL.md#named-associations-in-signed-conversions)
print the known 6.0.0 differences. Unexpected results and unrelated crashes
fail the suite.

## Timed comparison rules

The [timed suite](Timed.lean) uses the same Lean quotations as the native
tests and Infoview examples. It passes imported designs to `LeanVHDL.trace`
and writes the corresponding VHDL units in dependency order to a temporary
file. GHDL analyzes that file with `--std=08` and runs `bench` with VCD
output. Free-running clocks have the same inclusive stop time in both runs.
Other fixtures run to quiescence. Each invocation has a wall-clock timeout.

| Fixture labels for `timed --filter` | What the comparison exercises |
| --- | --- |
| `delta chain`, `delta glitch` | Settlement at initialization and within one femtosecond timestamp |
| `transport`, `inertial`, `rejection`, `cancellation` | Pulse boundaries, rejection intervals and replacement of future transactions |
| `contention`, `register`, `shared bus` | Resolution, edge sampling, vectors and repeated child instances |
| `attributes`, `postponed`, `postponed edge` | Event versus activity, timers and postponed resumption |
| `scratchpad`, `packet buffer`, `gray code` | Local arrays and records, matrix construction and aggregate destinations |
| `lane selector` | All twelve packet fields and both address signals across a reversed port map |
| `counter`, `controller`, `alu` | Persistent variables, branches, procedure calls and imported package bodies |

GHDL omits record signals from VCD. For `lane selector` only, the runner
inserts concurrent probes for the packet fields into both architectures
in the temporary GHDL source. A missing probe or duplicate path fails
the comparison. The extra probe delta is removed during settlement.

The [VCD reader](Vcd.lean) handles the line-oriented records emitted by
GHDL for these fixtures. It uses the declared timescale to obtain integer
femtoseconds. It reconstructs full paths from the scope stack and removes
the VCD range suffix from a vector name. It preserves the order of the
elements and all nine logic states. The supported numeric fixtures use
nonnegative integers. Missing initial samples, invalid widths, unknown
codes and timestamps that move backwards fail the run.

[History comparison](Histories.lean) checks both sets of paths. For each
signal, it keeps the final value at each timestamp, then removes consecutive
repeats. A mismatch reports the fixture, path and both histories in
femtoseconds. A missing transition fails even if the final values agree.
The runner reports an inverted transaction indicator separately. It also
identifies the exact GHDL 6.0.0 postponed wait outcome described in the
[decision table](../../VHDL2008StandardVsGHDL.md#timed-simulation).
Other mismatches fail the suite.

The [native checks](../Simulation/Comparison.lean) use synthetic VCD records
and native traces. They check that a delta-only pulse survives in the
simulator, that settlement removes it, and that changing a transition time
or just one postponed output cannot pass under either special rule.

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
