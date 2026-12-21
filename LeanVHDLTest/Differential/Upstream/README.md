<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Comparing external test suites

The upstream driver records what each compiler did with each input. A
successful command means it wrote the inventory. Check the rows before
drawing conclusions about agreement. The [comparison ledger](../../../VHDL2008StandardVsGHDL.md#upstream-test-suites)
explains the findings. The [native tests](../../Upstream) keep small
regressions runnable without GHDL or either source tree.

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
"$runner" upstream syntax "$ghdl_src/testsuite" "$out/syntax.tsv"
"$runner" upstream vests "$ghdl_src/testsuite/vests/vhdl-93/billowitch" "$out/vests.tsv"
"$runner" upstream syntax "$ieee_src/testbench" "$out/ieee-syntax.tsv"
"$runner" upstream ieee "$ieee_src/testbench" "$out/ieee.tsv"
"$runner" upstream ieee-length "$ieee_src/testbench" "$out/ieee-length.tsv"
```

The report path must be new. Each TSV has one header line. To group the
results by compiler outcome, use the second and third columns for syntax,
and the third and fourth columns for the other reports.

```sh
cut -f2,3 "$out/syntax.tsv" | tail -n +2 | sort | uniq -c
cut -f2-4 "$out/vests.tsv" | tail -n +2 | sort | uniq -c
cut -f3,4 "$out/ieee.tsv" | tail -n +2 | sort | uniq -c
```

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
experiment. The 182 file producer/consumer cases need an ordered working
directory, so the driver limits them to analysis. It also stops after
analysis for the 1,472 expected analyzer errors. To check acceptance,
LeanVHDL requests an absent top and GHDL uses `-s`. The execution driver
uses `--strict-bounds` in LeanVHDL and `-Werror=runtime-error` in GHDL.
These settings promote provable runtime failures to analysis errors.
Rerun an unexpected rejection without those options before treating it
as a language legality rule. The [small analysis cases](../../Upstream/Analysis.lean)
run with the same policy in `lake test` and `lake exe ghdl_tests`.

[IEEE](IEEE.lean) extracts each of the 172 named `run` branches in
`numeric_std_tb1` through `numeric_std_tb5`. It keeps the declarations
and test statements, replaces VUnit dispatch with a standalone process,
and appends a completion report and wait. It checks the expected number
of configurations per file. The 99 warning cases run twice with different
stopping levels, following `testbench/run.py`. Each simulator uses its
own implementation of the package. This checks the observed behavior of
LeanVHDL's numeric operations against GHDL's installed IEEE library.

The separate `ieee-length` experiment repeats only the 100 configurations
containing `assert f(...)'length = 0`. It replaces that expression with
`vector_length(f(...)) = 0`. Two overloads accept unconstrained `signed`
and `unsigned` parameters and return the formal object's length. The
original report stays intact. The other 31 IEEE benches and three support
files are included in the syntax inventory only.

[Execution](Execution.lean) keeps a short diagnostic for each tool.
A `witness` requires a successful exit and the expected note, either
`PASSED TEST` or the IEEE completion report. Compare the witness text
too. A `no-marker` result needs inspection. Some historical tests expect
manual review. An `assertion` may be the intended outcome at a warning
threshold. Compare the actual message and severity. `tool-error` records
an execution failure separately from VHDL rejection. The CLI allows
1,000,000 instructions per activation here to accommodate long arithmetic
loops. Its usual limit remains 10,000.
