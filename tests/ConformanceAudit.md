<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# VHDL-2008 conformance audit

[Clause inventory](VHDL2008Conformance.md) · [Results by suite](README.md) · [Reproduction commands](README.md#rerun-the-tests)

The December 2026 review started at `62cc0ef`. The inventory follows the
[contents of IEEE 1076-2008](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=9)
through the first level of subclauses. The 204 rows include the annexes,
reference material and excluded PSL and VHPI entries. Each row covers a topic.
The standard contains further rules within those topics, so counting rows
marked **Tested** would give a misleading conformance percentage.

## Results after the fixes

The [run record](runs/conformance-audit.json) gives the tool versions, times
and a checksum of the [statistics](data/statistics.json). The rows below
answer different questions and some use the same inputs.

| Test set | What happened |
| --- | --- |
| [Native](Native.md) | All 42 modules passed. |
| [Local comparisons](README.md#local-comparisons-with-ghdl) | Of 870 comparisons, 748 had the same outcome. The 122 differences include 30 [GHDL crashes](GHDL/Crashes.md). |
| [GHDL syntax](README.md#ghdl-testsuite) | Out of 9,668 files, both parsers accepted 8,514 and rejected 832. GHDL alone accepted 113, LeanVHDL alone accepted 102 and GHDL crashed on 107. |
| [VESTs compliant designs](VESTs/compliant.md) | Both tools reached the expected success report in 1,394 of 1,427 designs. |
| [VESTs analysis errors](VESTs/analysis-error.md) | Both rejected 1,438 of 1,472 designs. Both accepted 33 historical negatives under 2008 rules. Only LeanVHDL accepted the multidimensional alias in `tc177`. |
| [VESTs simulation errors](VESTs/simulation-error.md) | Both tools stopped in all 15 cases. LeanVHDL caught two during elaboration. |
| [VESTs configurations](VESTs/configurations.md) and [paired files](VESTs/file-execution.md) | Both tools reached all 10 configuration success reports and 177 of the 182 file reports. Both rejected three designs and lacked producer output for two more. |
| [NUMERIC_STD](IEEE/ieee.md) and [NUMERIC_BIT](IEEE/ieee-bit.md) | Of 458 configurations, both reached 188 success reports, stopped at 86 matching assertions and rejected 184 during analysis. |
| [Adapted NUMERIC_STD](IEEE/ieee-length.md) and [NUMERIC_BIT](IEEE/ieee-bit-length.md) | Repeating those 184 cases with a typed parameter gave 114 shared success reports and 70 matching assertion stops. |
| [IEEE package workers](README.md#ieee-package-tests) | All 104 unsigned, 98 fixed-point, 169 floating-point and 89 real and complex math cases matched GHDL. The [additional experiments](IEEE/exploratory.md) include a separate run of part of the same fixed-point bench. |

Of the 558 VESTs rows with different result labels, 536 are shared
rejections. LeanVHDL reports an input error and the GHDL driver groups
these errors under analysis. The [language decisions](../VHDL2008StandardVsGHDL.md)
explain the alias rule and the [33 historical negatives](../VHDL2008StandardVsGHDL.md#historical-negatives-accepted-under-vhdl-2008).

## Findings

The checks below use small designs to isolate a rule. The last column links
to the regressions that exercise it. These cases are part of the ordinary
test suites and should not be added to the [published totals](Statistics.md).

| Clause | What the first run exposed | Expected behavior and regression |
| --- | --- | --- |
| [3.4.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=27) | The parser expected a block immediately after the USE clauses in a configuration. | [Accept an attribute specification and a group declaration](../LeanVHDLTest/Simulation/Declarations.lean) before the block. |
| [5.2.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=50) | LeanVHDL accepted a bare type name after RANGE in the physical type in VESTs `tc200`. | [Require two endpoints and a direction or a range attribute](../LeanVHDLTest/Upstream/Analysis.lean). A scalar type does not have the array attribute `'range`. |
| [5.3.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=59), [5.3.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=65), 6.3 | Arrays of vectors and records worked when their fields already had fixed bounds. Specifying those bounds at the object declaration failed. | [Keep the bounds on the subtype](../LeanVHDLTest/Simulation/Declarations.lean). Two objects of one record type can have different directions. Check nested indexing, writes and an open outer index. |
| [7.3.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=112) | LeanVHDL rejected a simple configuration specification ending with `end for;`. | [Accept the optional terminator](../LeanVHDLTest/Simulation/Declarations.lean). An explicit specification still needs its entity aspect. |
| [13.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=210), 13.5 | A test expected an implicit WORK inside STANDARD. It also expected every repeated package to be a duplicate. | [Check the exception for STANDARD and the visibility of WORK in a consumer](../LeanVHDLTest/Standard/Index.lean). The latest primary is active. Bootstrap checks that the active STANDARD is the embedded one. |
| 14.4 | A run stopped at a failure report but exported a later write from the same initializer. | [Replay the checked design with different severity settings](../LeanVHDLTest/Simulation/Language.lean). The stopped run exports only 11. Continuing also exports 37. The stopping threshold is a simulator setting. |
| [15.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=242) | The lexer accepted `10ns`. | [Require a separator](../LeanVHDLTest/Frontend/Parser.lean). Both `10 ns` and `10/* gap */ns` work. The width in `10X"0"` belongs to the same token. |
| [16.2.4](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=260) | An event attribute on a dynamically indexed signal failed only when simulation started. | [Check the static signal name during analysis](../LeanVHDLTest/Simulation/Language.lean). An ordinary indexed assignment may still use a variable index. |

The five invalid VESTs designs `tc327`, `tc928`, `tc1094`, `tc2402` and
`tc2574` used to produce generic unsupported diagnostics. The
[analysis regressions](../LeanVHDLTest/Upstream/Analysis.lean) require
source errors for invalid index ranges, a library used as a type, a matrix
slice, a record choice expression and an incomplete type without a completion.

## What the results establish

- [Native tests](Native.md) check the expected values, traces and diagnostics.
  A single module can contain many checks.
- [GHDL source listings](README.md#ghdl-testsuite) compare syntax only.
  [Local comparisons](README.md#local-comparisons-with-ghdl) also exercise
  elaboration and simulation. The [difference ledger](../VHDL2008StandardVsGHDL.md)
  distinguishes language decisions from crashes and tool settings.
- [VESTs](VESTs/compliant.md) uses VHDL-93 inputs in VHDL-2008 mode. Both tools
  reaching a success report shows the checked behavior ran. It says nothing
  about unobserved signal transitions.
- [IEEE tests](../LeanVHDLTest/Differential/Upstream/README.md#which-ieee-tests-run)
  use the working group's 2019 sources. Both analyzers reject 184 configurations
  with a direct `'length` on a function result. The separate tests use a typed
  parameter and exercise the arithmetic. They reuse the same configurations.
- [Bit strings and matching statements](BitStringsAndMatching.md) were also
  rerun independently. The 14 valid cases and two invalid literals gave the
  expected outcomes in both tools.

## Limits

Initialization has tests for object order, shared state and file effects.
The [scheduler](../LeanVHDL/Simulation/Scheduler.lean) selects the visible file
state for a severity stop after elaboration. The tests do not establish that
a later elaboration error can never mask an earlier report. The
[lexer](../LeanVHDL/VHDLFrontEnd/Lexer.lean) preserves vendor directives and
diagnoses PROTECT. It cannot process a protected envelope.
