<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Bit strings and matching statements

[Conformance inventory](VHDL2008Conformance.md) · [Language comparisons](GHDL/Language.md)

LeanVHDL at `87eb003` and GHDL 6.0.0 in VHDL-2008 mode agreed on all
16 checks. Both tools produced the expected values in 14 cases and
rejected two invalid literals during analysis. These results are separate
from the [published suite totals](Statistics.md). The [original results for
`b24a631`](https://github.com/Shreyas4991/LeanVHDL/blob/06c35d9946760f4ccce0a30b01c0fe1ba180bdf5/tests/VHDL2008Conformance.md#checkpoint-20-baseline)
are available for comparison.

| [§15.8](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=246) literal | Expected `bit_vector` or error | LeanVHDL | GHDL |
| --- | --- | --- | --- |
| `X"F"` | `1111` | Passed | Passed |
| `8X"F"` | `00001111` | Passed | Passed |
| `8SX"F"` | `11111111` | Passed | Passed |
| `D"10"` | `1010` | Passed | Passed |
| `3UX"7"` | `111` | Passed | Passed |
| `3SX"F"` | `111` | Passed | Passed |
| `3UX"F"` | Error, discards a nonzero bit | Rejected | Rejected |
| `3SX"4"` | Error, discarded bit differs from retained sign | Rejected | Rejected |

Each statement runs twice, once in its ordinary form and once with
`case?` or `select?`. The selector is a `bit` initialized to `'0'`.
The assignment tests check for `'1'` immediately on variables and after
1 ns on signals. The case tests fail if the fallback branch runs.

| Clause | Statement | Ordinary form, both tools | Matching form, LeanVHDL | Matching form, GHDL |
| --- | --- | --- | --- | --- |
| 10.5 | Sequential signal assignment | Passed | Passed | Passed |
| 10.6 | Variable assignment | Passed | Passed | Passed |
| 10.9 | Case statement | Passed | Passed | Passed |
| 11.6 | Concurrent signal assignment | Passed | Passed | Passed |

The [Lean tests](../LeanVHDLTest/Simulation/Language.lean) cover the cases above, weak levels,
don't-care positions, overlapping choices, illegal selectors and incomplete
coverage. They check a selected variable immediately, signal updates after
the scheduled delay, and all four binary inputs of a synthesized decoder.
