<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Comparing external test suites

The upstream driver records what each compiler did with each input. A
successful TSV command means it wrote the inventory. The `ieee-unsigned`,
`ieee-fixed`, `ieee-float` and `ieee-math` commands compare messages directly and fail on a difference. Check the rows before
drawing conclusions about agreement. The [comparison ledger](../../../VHDL2008StandardVsGHDL.md#upstream-test-suites)
explains the findings. The [native tests](../../Upstream) keep small
regressions runnable without GHDL or either source tree.

The [test index](../../../tests/README.md) includes one row for every
file, manifest entry, numeric configuration and adapted worker case.
The [report commands](../../../ImplementationNotes.md#test-reports) run
the inventories and update the JSON and Markdown together.

## Reproducing the audit

Use GHDL 6.0.0 on PATH. The inputs were the [GHDL v6.0.0 release](https://github.com/ghdl/ghdl/tree/v6.0.0/testsuite)
and [IEEE-SA package tests at 586ebeb](https://github.com/ieee-sa/IEEE-1076-Packages/tree/586ebeb9c3fcefd1ac9a07ce749d0e01e678503e/testbench).
The latter are working group materials from 2019. They exercise library
functions and cannot certify a VHDL-2008 implementation.

From the project root, set `ghdl_src` and `ieee_src` to the corresponding
extracted repositories. The following example uses local directories in
the ignored `notes/` tree. Only run trusted inputs. The driver creates
temporary working directories and invokes the simulators directly. It
does not run downloaded shell scripts or install VUnit.

```sh
ghdl_src=notes/upstream/ghdl-6.0.0
ieee_src=notes/upstream/IEEE-1076-Packages-master
mkdir -p notes/upstream
out=$(mktemp -d notes/upstream/run.XXXXXX)
lake build leanvhdl ghdl_tests
runner=.lake/build/bin/ghdl_tests
"$runner" upstream rtl "$ghdl_src/testsuite"
"$runner" upstream syntax "$ghdl_src/testsuite" "$out/syntax.tsv"
"$runner" upstream vests "$ghdl_src/testsuite/vests/vhdl-93/billowitch" "$out/vests.tsv"
"$runner" upstream vests-files "$ghdl_src/testsuite/vests/vhdl-93/billowitch" "$out/vests-files.tsv"
"$runner" upstream vests-config "$ghdl_src/testsuite/vests/vhdl-93/billowitch" "$out/vests-config.tsv"
"$runner" upstream syntax "$ieee_src/testbench" "$out/ieee-syntax.tsv"
"$runner" upstream ieee "$ieee_src/testbench" "$out/ieee.tsv"
"$runner" upstream ieee-length "$ieee_src/testbench" "$out/ieee-length.tsv"
"$runner" upstream ieee-bit "$ieee_src/testbench" "$out/ieee-bit.tsv"
"$runner" upstream ieee-bit-length "$ieee_src/testbench" "$out/ieee-bit-length.tsv"
"$runner" upstream ieee-unsigned "$ieee_src/testbench"
"$runner" upstream ieee-fixed "$ieee_src/testbench"
"$runner" upstream ieee-float "$ieee_src/testbench"
"$runner" upstream ieee-math "$ieee_src/testbench"
"$runner" upstream exploratory "$ieee_src/testbench"
```

The report path must be new. Each TSV has one header line. To group the
results by compiler outcome, use the second and third columns for syntax,
and the third and fourth columns for the other reports.

```sh
cut -f2,3 "$out/syntax.tsv" | tail -n +2 | sort | uniq -c
cut -f2-4 "$out/vests.tsv" | tail -n +2 | sort | uniq -c
cut -f3,4 "$out/ieee.tsv" | tail -n +2 | sort | uniq -c
```

## Which GHDL designs run?

The syntax inventory reads individual files. The [RTL driver](RTL.lean)
also compiles complete designs in dependency order. Its [testbenches](RTL/Benches.lean)
supply clocks, reset, deterministic inputs and expected values. We use
three designs whose behavior can be checked independently in a short run.

| Source under `testsuite` | Selection reason | What would fail the check |
| --- | --- | --- |
| `gna/issue3123` | Counter with a clock divider and synchronous reset | A wrong time at any of 122 ticks, including the first minute rollover, or a stale value after reset |
| `synth/issue2740` | Six-file UART hierarchy with configurable parity and debounce | Missing byte, changed receive cycle, wrong report time, frame or parity error |
| `synth/issue412` | Generic memory whose word type has an inline constraint | Wrong head on a full queue, wrong ready or valid flag, lost data after wrapping or simultaneous reads and writes |

The [results](../../../tests/GHDL/RTL.md) distinguish compilation of
the original FIFO from simulation of GHDL’s netlist. A known LLVM crash
must match the wrapper, version and diagnostic and pass `ghdl -s`. Any
other crash fails the run. The same command runs [generic type checks](../../../tests/GHDL/GenericTypes.md)
without the external designs to isolate the rules used by the FIFO.
It writes `.lake/test-results/rtl.json`. Use
`LEAN_NUM_THREADS=2 python3 tools/test_reports.py rtl --verify` to check
the source hashes and compare the results with the published snapshot.

## Which IEEE tests run?

The syntax inventory includes every VHDL file in the pinned `testbench`
directory. The simulation drivers name benches explicitly. We started
with the numeric packages because those were the implementations under
review. The upstream VUnit runner selects cases, supplies configuration
and sometimes evaluates checks. To run the same design in LeanVHDL and
GHDL without VUnit, we need to reproduce that work for each bench.

The table uses file stems. Each name has the extension `.vhdl`.

| Files | Count | What runs and why |
| --- | ---: | --- |
| `numeric_std_tb1` through `numeric_std_tb5`, `numeric_bit_tb1` through `numeric_bit_tb5` | 10 | [Branch driver](IEEE.lean). Each named branch becomes a process with the upstream stopping levels. Both tools receive the same statements. Blocked configurations stay in the original results. |
| `test_nbuns`, `test_nuns`, `test_nuns_su` | 3 | [Worker driver](Unsigned.lean). Run every active group with the typed length helper described below. |
| `test_fixed_nr`, `test_fixed2` | 2 | Run the three truncating and wrapping groups and all 95 groups of the second bench. Keep all 18 deliberate string conversion failures. |
| `test_fp32`, `test_fpfixed`, `test_fphdl`, `test_fphdl128`, `test_fphdl16`, `test_fphdlbase`, `test_fphdl64` | 7 | Run the single binary128 process and all active worker groups in the other six benches. Keep deliberate errors and check that later groups still run. |
| `real_tests`, `complex_tests` | 2 | Run the workers with the upstream error calculations and thresholds. VHDL assertions replace VUnit checks. |
| `test_fixed`, `test_fixed3` | 2 | [Coverage driver](../../../tests/IEEE/exploratory.md). Measure each full design. Separately run the first 23 groups of `test_fixed3` without the file process to isolate the dependence on user files. |
| `test_bminmax`, `test_breduce_pack`, `test_bstring`, `test_logical`, `test_minmax`, `test_new1164`, `test_reduce`, `test_reduce_pack`, `test_shift`, `test_string` | 10 | The coverage driver runs the original loops of `test_shift` and selects all active groups in the other nine. It records blocked designs, failed assertions and differences in diagnostic output. |
| `fixed_noround_pkg`, `float_noround_pkg`, `float_roundneg_pkg` | 3 | Package instances used by the workers. They have no independent test process. |

The generator checks that all 36 benches have a primary comparison.
The branch driver records each configuration, including rejections.
The strict worker comparisons require the expected case and error counts
and matching message streams. The coverage driver records a row for
each whole design, even if LeanVHDL stops at analysis. GHDL must reach
every case and the final marker. A successful coverage command means the
measurements are complete. Read the two outcome columns for agreement.

In `test_bminmax` the clock assertions require the first edge at 2 ns.
Only a delta separates its selections. The string and logic workers
in `test_string` and `test_new1164` need a fresh start pulse and a
reset completion signal for each group. The driver re-arms these
signals without changing the assertions. An unexpected dispatch layout
or missing reference marker stops publication of the new snapshot.

The optional `--filter` argument to `exploratory` selects one file stem.
For example, `"$runner" upstream exploratory "$ieee_src/testbench" --filter test_logical`
checks all 15 groups and the deliberate unequal-width assertions. Filtered
runs never publish a partial snapshot.

## What each comparison measures

[Syntax](Inventory.lean) visits all `.vhd` and `.vhdl` files, including
intentionally malformed inputs. LeanVHDL parses and reconstructs the
decoded source. GHDL lists units using `-f --std=08`. Some parser errors
return zero, so the runner also checks stderr. The report retains the
diagnostic and listed units. A match here says nothing about binding,
simulation, synthesis, foreign interfaces or other language revisions.

[VESTs](Vests.lean) reads enabled Billowitch entries from the three
`.exp` manifests. It honors `ENTITY=` and otherwise uses the last entity.
These are historical VHDL-93 tests. Both tools use VHDL-2008 in this
experiment. The main inventory analyzes the 182 file cases independently.
The [file transfer simulations](../../../tests/VESTs/file-execution.md)
replay the 93 writers and 89 readers in manifest order. A reader uses
the latest preceding writer for that file name. Each pair gets an isolated
directory. GHDL consumes its own binary files. LeanVHDL transfers the
named records in memory between two fresh simulations. A missing file
blocks the reader only on the affected side. Each successful execution
requires a `PASSED TEST` message.

The main inventory also stops after analysis for the 1,472 expected analyzer errors. To check acceptance,
LeanVHDL requests an absent top and GHDL uses `-s`. The execution driver
uses `--strict-bounds` in LeanVHDL and `-Werror=runtime-error` in GHDL.
These settings promote provable runtime failures to analysis errors.
Rerun an unexpected rejection without those options before treating it
as a language legality rule. The [small analysis cases](../../Upstream/Analysis.lean)
run with the same policy in `lake test` and `lake exe ghdl_tests`.

Ten entity tops leave the component containing the test unbound. The
[`vests-config` probes](../../../tests/VESTs/configurations.md) use the
same files with their outer configuration names as tops. The reviewed
list in [Vests.lean](Vests.lean) keeps those names stable across reruns.
Both tools receive the same top. The 3,096 original outcomes remain
separate. The eleventh missing success marker, `tc217`, comes from
inconsistent assertions in the source.

[IEEE](IEEE.lean) extracts 172 named branches from `numeric_std_tb1`
through `numeric_std_tb5` and 130 from the corresponding `numeric_bit`
files. It keeps declarations and test statements and replaces VUnit
dispatch with a standalone process. A completion report precedes the
final wait. The driver checks the number of configurations per file.
Following `testbench/run.py`, 99 STD and 57 BIT warning cases run twice
at different stopping levels. Each simulator uses its own package.

The separate `ieee-length` and `ieee-bit-length` runs repeat only the 100
and 84 configurations containing `assert f(...)'length = 0`. They replace
that expression with `vector_length(f(...)) = 0`. Overloads accept
unconstrained `signed` and `unsigned` parameters and return the formal
object's length. Keep the two original reports for comparison.

[Unsigned](Unsigned.lean) runs the 104 active cases from `test_nbuns`,
`test_nuns` and `test_nuns_su`. Each bench runs once with a selector
instead of VUnit. Tests start one nanosecond apart and wait for the
original workers to finish. The same length adaptation uses `bit_vector`
or `std_ulogic_vector`. These runs allow five million statements per
activation for the nested loops. The driver checks case order and
completion, then compares every message, including the four expected
error reports per logic bench.

The `ieee-fixed` command uses the same worker selector for all three
active groups of `test_fixed_nr`. It includes the upstream
`fixed_noround_pkg.vhdl` instantiation and the original math import.
It also runs `test_fixed2` with its original arithmetic and assertions.
See the [coverage limits](../../../VHDL2008StandardVsGHDL.md#ieee-sa-package-tests).

The `ieee-float` command runs `test_fphdl128` as a single process, then
the five `test_fphdl16` groups, the four `test_fpfixed` groups and
the 14 `test_fphdl` groups, followed by the binary32, base and binary64 benches.
It keeps the original assertions, imports
and the `float_noround_pkg` and `float_roundneg_pkg` instantiations.
The `test_fp32` and `test_fphdlbase` workers check recovery after deliberate
errors. The selector lowers `start_fromstrtest` after completion so that
the following case gets a new event. The comparison includes the time,
kind, severity and text of every diagnostic, including trailing spaces.

The `ieee-math` command runs all 31 real and 58 complex groups. The
adapter keeps the default summary mode and replaces VUnit's two check
procedures with assertions on the same predicates. The original error
calculations and thresholds remain in the workers. Every group and the
final completion report must appear in both traces.

[Execution](Execution.lean) keeps a short diagnostic for each tool.
A `witness` requires a successful exit and the expected note, either
`PASSED TEST` or the IEEE completion report. Compare the witness text
too. A `no-marker` result needs inspection. Some historical tests expect
manual review. An `assertion` may be the intended outcome at a warning
threshold. Compare the actual message and severity. A GHDL internal
failure is recorded as `crash` and included in the
[crash report](../../../tests/GHDL/Crashes.md). `tool-error` records
an execution failure separately from VHDL rejection. The CLI allows
1,000,000 instructions per activation here to accommodate long arithmetic
loops. Its usual limit remains 10,000.
