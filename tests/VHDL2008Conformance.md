<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# VHDL-2008 conformance inventory

[All test reports](README.md) · [Measured results](Statistics.md) · [Reviewed differences with GHDL](../VHDL2008StandardVsGHDL.md)

This inventory maps [IEEE Std 1076-2008](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=8)
to LeanVHDL source, tests and remaining work. The starting revision is `b24a631`.
**Start with checkpoint 20**. The lexer already recognizes `8X"F"`, but analysis
rejects it. The same separation between syntax and semantics applies to `case?`
and `select?`.

| Status | Meaning |
| --- | --- |
| Tested | The linked tests exercise the listed behavior. Other rules in the clause still need review. |
| Partial | Some cases work and a specific limitation is known. |
| Missing | The named construct or operation has no working implementation in the indicated stage. |
| Review | The evidence is incomplete or a difference still needs a decision against the 2008 rules. |

Each row covers the named behavior. No row certifies an entire clause.
The last column gives the checkpoint for follow-up. Clauses 1–2 establish
scope, terminology and references for the review. The language and simulation
work starts at clause 3. Sections 17–24 cover additional interfaces and directives.

## Checkpoint 20 baseline

The following small probes ran with LeanVHDL at `b24a631` and GHDL 6.0.0 in
2008 mode. They are separate from the [published suite totals](Statistics.md).
A successful run reached a report after checking the value. Unsupported means
analysis stopped before simulation, including on the two illegal literals.

| [§15.8](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=246) literal | Expected `bit_vector` or error | LeanVHDL | GHDL |
| --- | --- | --- | --- |
| `X"F"` | `1111` | Passed | Passed |
| `8X"F"` | `00001111` | Unsupported | Passed |
| `8SX"F"` | `11111111` | Unsupported | Passed |
| `D"10"` | `1010` | Unsupported | Passed |
| `3UX"7"` | `111` | Unsupported | Passed |
| `3SX"F"` | `111` | Unsupported | Passed |
| `3UX"F"` | Error, discards a nonzero bit | Unsupported | Rejected |
| `3SX"4"` | Error, discarded bit differs from retained sign | Unsupported | Rejected |

For the statement probes the selector is a `bit` initialized to `'0'`.
The selected branch writes `'1'` and the fallback writes `'0'`. Check variables
immediately and signals after 1 ns. For `case`, the first branch does nothing
and the fallback raises a failure. The ordinary forms provide a control for
each matching form.

| Clause | Statement | Ordinary form, both tools | Matching form, LeanVHDL | Matching form, GHDL |
| --- | --- | --- | --- | --- |
| 10.5 | Sequential signal assignment | Passed | Unsupported | Passed |
| 10.6 | Variable assignment | Passed | Unsupported | Passed |
| 10.9 | Case statement | Passed | Unsupported | Passed |
| 11.6 | Concurrent signal assignment | Passed | Unsupported | Passed |

The next tests need `std_ulogic` choices with don't-care positions, overlapping
choices, illegal selectors and coverage checks. These BIT probes only establish
whether each statement reaches execution.

## How to maintain the inventory

Follow the [reproduction guide](README.md#reproducing-the-results) for suite results.
For each change, link the native test and any comparison report, record the
stage reached and the expected value or diagnostic, and update the affected
row. Keep the historical baseline above intact. The report renderer leaves this
reviewed file alone.

VESTs uses historical VHDL-93 expectations. Check each difference against the
[2008 revision rules](../VHDL2008StandardVsGHDL.md#historical-negatives-accepted-under-vhdl-2008).
A parser pass, an unsupported diagnostic and a GHDL crash each leave the
simulation result unknown. The [IEEE test selection](../LeanVHDLTest/Differential/Upstream/README.md#which-ieee-tests-run)
also limits what can be inferred from package results.

