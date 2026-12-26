<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# VHDL-2008 conformance audit

[Clause inventory](VHDL2008Conformance.md) · [Rules and test code](RuleCoverage.md) · [Results by suite](README.md) · [Reproduction commands](README.md#rerun-the-tests)

The first review started at `62cc0ef`. The follow-up started at `a88bb8c`,
after the parser split and the changes to file snapshots during elaboration.
The inventory follows the
[contents of IEEE 1076-2008](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=9)
through the first level of subclauses. The 204 rows include the annexes,
reference material and excluded PSL and VHPI entries. Each row covers a topic.
The standard contains further rules within those topics, so counting rows
marked **Tested** would give a misleading conformance percentage.

## Predefined minimum and maximum

At `22ab0a3` LeanVHDL rejected `maximum(3, 7)` during overload resolution.
The index declared the two-argument functions for a few logic types and
omitted the single-array forms. The [regression designs](../LeanVHDLTest/Standard/Extrema.lean)
now check scalar calls, reduction of a single array and comparison of two
arrays. They also check that a matrix cannot be reduced and that two real
vectors cannot use the predefined binary overload.

The [three-way report](NVC/Extrema.md) records the outcomes. The
[decision table](../VHDL2008StandardVsGHDL.md#predefined-minimum-and-maximum)
explains the named arguments, bounds on equal values and GHDL compiler crashes.

## Port bounds, source identity and nested packages

The [focused comparison](runs/port-bounds.json) repeated 88 language cases
with unchanged results and added 23. LeanVHDL completed 16 new designs
and rejected seven invalid ones. GHDL agreed on 11 of the 23. It crashed
on seven, failed assertions in two and rejected three that LeanVHDL ran.
The [decision table](../VHDL2008StandardVsGHDL.md#port-bounds-and-nested-generic-packages)
explains each difference and the open question about signal parameters.

| What the test checks | How it detects the problem |
| --- | --- |
| [Converted port bounds](../LeanVHDLTest/Simulation/PortBounds.lean#L18) | Check direction and both endpoints inside the child. Two ranges of the same length can disagree. |
| [Input timing](../LeanVHDLTest/Simulation/PortBounds.lean#L233) | Compare a direct conversion with an [explicit inertial expression](../LeanVHDLTest/Simulation/PortBounds.lean#L273) before and after the first delta. |
| [Composite resolution](../LeanVHDLTest/Simulation/PortBounds.lean#L315) | Inspect both driver values inside the resolver. Swapping one bit between `00` and `11` leaves their OR unchanged. |
| [Nested generic packages](../LeanVHDLTest/Simulation/Declarations.lean#L310) | Instantiate two versions with different widths and private masks. Check visibility at the original body declaration. |

## Port conversions, package bodies and time resolution

At `e7f9fad` LeanVHDL rejected the three examples below during analysis.
All three now reach the `completed` report in LeanVHDL and GHDL 6.0.0
(`e589c698c`, LLVM, `--std=08`). The [language tests](GHDL/Language.md)
also check the related cases in this table.

| Rule | What changed | Regression |
| --- | --- | --- |
| [§6.5.7.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=97) | A conversion can consume a port element, record field or slice. Both directions retain their selected bounds. | [Mixed direct and converted bits](../LeanVHDLTest/Simulation/PortConversions.lean#L162), [slices](../LeanVHDLTest/Simulation/PortConversions.lean#L203) and [bidirectional elements](../LeanVHDLTest/Simulation/PortConversions.lean#L317) |
| [§14.7.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=231) | A conversion runs at initialization and when its source is active. The simulator preserves effects on shared state. | [Count calls and check their times](../LeanVHDLTest/Simulation/PortConversions.lean#L253), [interrupt a call](../LeanVHDLTest/Simulation/Language.lean#L710) |
| [§16.5](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=289) | `std.env.resolution_limit` returns the scheduler's time resolution as `DELAY_LENGTH`. | [Result type](../LeanVHDLTest/Standard/Bootstrap.lean#L190) and [imported, selected and hidden names](../LeanVHDLTest/Simulation/Declarations.lean#L244) |
| [§§4.8–4.9](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=45) | Each generic instance links the nested body to its own declaration and enclosing private scope. | [Two widths and private state](../LeanVHDLTest/Simulation/Declarations.lean#L270), [visibility failures](../LeanVHDLTest/Simulation/Language.lean#L722) |

Both tools also passed the [recursive timer](../LeanVHDLTest/Simulation/Declarations.lean#L387)
and [unconstrained record result](../LeanVHDLTest/Simulation/Declarations.lean#L416).
The timer belongs to a signal in the enclosing architecture. A signal
parameter has [different restrictions](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=36).

The [local run](runs/port-conversions.json) repeated all 892 previous
comparisons without changing any result. Of the ten additions, eight
completed in both simulators. GHDL crashed during analysis of the other
two. LeanVHDL used the caller's constant when its name matched the port
and rejected the generic index. The [comparison notes](../VHDL2008StandardVsGHDL.md#port-conversions-and-time-resolution)
explain both decisions and the visibility question in the first case.

To rerun just the language cases, use
`LEAN_NUM_THREADS=2 python3 tools/test_reports.py language`. The
[previous full run](#results-after-the-fixes) predates these fixes.
An “unsupported” count of zero in the [statistics](Statistics.md) describes
only the inputs and diagnostics in the saved snapshots.

### Reproduce a case

Build once with `lake build leanvhdl`. Save one example as `design.vhdl`
in a fresh directory for each variant. From the repository root, set
`case_dir` to that directory. Run the two tools independently so that a
failed analysis in one does not skip the other.

```sh
.lake/build/bin/leanvhdl simulate bench "$case_dir/design.vhdl"
(
  cd "$case_dir" &&
  ghdl -a --std=08 design.vhdl &&
  ghdl --elab-run --std=08 bench --assert-level=error
)
```

### Output conversions

The one-bit vector makes the association complete. The selected element
belongs to the child port on the left of `=>`. The [existing passing test](../LeanVHDLTest/Simulation/PortConversions.lean#L19)
selects an element of the parent signal on the right.

```vhdl
entity cell is
  port (q : out bit_vector(0 to 0));
end entity;

architecture rtl of cell is
begin
  q <= "1";
end architecture;

entity bench is
end entity;

architecture rtl of bench is
  function high(b : bit) return boolean is
  begin
    return b = '1';
  end function;
  signal a : boolean;
begin
  u : entity work.cell
    port map (
      high(q(0)) => a
    );
  process
  begin
    wait for 1 ns;
    assert a severity failure;
    report "completed";
    wait;
  end process;
end architecture;
```

For the whole-port control, change `bit_vector(0 to 0)` to `bit`, `"1"` to
`'1'` and `high(q(0))` to `high(q)`. Both tools complete at 1 ns.
Starting with that scalar control, change only `function high` to
`impure function high` to exercise the impure call. Both variants now pass. The
[protected counter](../LeanVHDLTest/Simulation/PortConversions.lean#L253)
distinguishes a repeated transaction from an unrelated signal update.

### Time resolution

Both simulators use 1 fs in this test. The expected value depends on the
simulator setting. Replacing `std.env.resolution_limit` with `std.standard.now`
checks that the wait reaches 1 fs in both tools.

```vhdl
entity bench is
end entity;

architecture rtl of bench is
begin
  process
  begin
    wait for 1 fs;
    assert std.env.resolution_limit = 1 fs severity failure;
    report "completed";
    wait;
  end process;
end architecture;
```

## Results after the fixes

The [full regression run](runs/systems.json) based on `f63c7dd` predates
the examples above. It repeated the native, local,
scheduling, upstream RTL, syntax, VESTs and IEEE tests. Compared with
`f63c7dd`, no existing outcome changed. Four [VESTs diagnostics](VESTs/analysis-error.md)
still had the wording from before `61137a9` in the saved results. The
updated messages identify incomplete subtype constraints in `tc151`,
`tc390` and `tc391` and an allocation without bounds or a value in
`tc2560`. Both tools still reject all four during analysis.

All 14 new cases completed in both simulators. The [chained FIFO tests](GHDL/FIFOChain.md)
check 120 bytes across five schedules, a short waveform and a reset while
the bridge clock is stopped. The [UART tests](GHDL/UART.md) check 30
back-to-back frames across five clock settings, a two-frame waveform
and a receiver handling invalid input. The two sets exercise digital
simulation. They cannot establish the safety of a physical clock crossing.

| System | LeanVHDL and GHDL both completed |
| --- | ---: |
| [Multi-master bus and memory](GHDL/SharedMemory.md) | 5 of 5 |
| [Pipelined processor](GHDL/Pipeline.md) | 9 of 9 |
| [Chained FIFOs](GHDL/FIFOChain.md) | 7 of 7 |
| [UART](GHDL/UART.md) | 7 of 7 |

These 28 cases are part of the 59 [scheduling comparisons](Statistics.md).
Of the remaining 31 cases, 24 had the same outcome. The seven previously
documented [differences](GHDL/Scheduling.md) include five GHDL internal errors.

Both simulators passed all nine [processor tests](GHDL/Pipeline.md).
Eight generated runs checked 149 completed instructions over 261 rising
edges outside reset. Each run checked which registers and memory elements
received writes, even when the value stayed the same. The ninth case
checks a waveform at fixed times. The [run record](runs/pipeline.json)
lists the counts for each program. The stall and branch penalties are
properties of this processor design.

The [shared memory tests](GHDL/SharedMemory.md) added five comparisons.
Both simulators met the expected results for a short example and four
longer schedules covering 359 rising edges. The [run record](runs/shared-memory.json)
keeps the new cases separate from the earlier scheduling comparisons.
The arbitration policy belongs to this design. The VHDL rules under test
include delayed signal updates, slice assignments and procedure suspension.

The [independent clock tests](GHDL/ClockDomains.md) and [exponent tests](GHDL/Powers.md)
added 12 cases to the scheduling group. Both simulators agreed on all 12.
Seven runs transferred 336 bytes in total. The [run record](runs/clock-domains.json)
separates the new results from the 19 earlier scheduling cases.

The [scheduling comparison](GHDL/Scheduling.md) checks two orders of the
same bus drivers, six reset timings, wait deadlines and delayed signals.
LeanVHDL met all 19 expectations, including one required rejection. GHDL
agreed on 12, reported five internal failures, rejected valid array bounds
and missed activity on an unchanged bit. The [run record](runs/scheduling.json)
keeps these counts separate from earlier comparisons.

The [RTL run](runs/generic-rtl.json) added [five design comparisons](GHDL/RTL.md)
and [eleven generic type checks](GHDL/GenericTypes.md). All LeanVHDL results
met their expected outcomes. GHDL matched eleven, rejected two valid
subtype indications and crashed three times. One crash prevented source
simulation of the FIFO. Its separately synthesized netlist passed the same
50-byte sequence. The two FIFO rows share a single LeanVHDL run.

The [synthesis comparisons](runs/generic-rtl.json) agreed across LeanVHDL,
GHDL, CircuitIR and two Verilog modes on 16 bit reversals, 9 latch samples
and 36 sequencer samples. These are separate from the 16 RTL report rows.

The [composite comparison](runs/composite-bounds.json) refreshed the
[Arrays](GHDL/Arrays.md), [Records](GHDL/Records.md),
[Aggregates](GHDL/Aggregates.md) and [Subprograms](GHDL/Subprograms.md)
reports. Of 144 comparisons, 126 matched, including all 22 new cases.
The other 18 differences were already recorded, including 11 GHDL crashes.
The [earlier audit](runs/initialization-and-directives.json) and
[original run](runs/conformance-audit.json) describe the other inputs.
The [statistics](data/statistics.json) combine the latest results for each suite.

| Test set | What happened |
| --- | --- |
| [Native](Native.md) | All 42 modules passed. |
| [Local comparisons](README.md#local-comparisons-with-ghdl) | The [statistics](Statistics.md) track matching outcomes and differences across all local suites. The [crash report](GHDL/Crashes.md) identifies internal GHDL errors separately. |
| [GHDL syntax](README.md#ghdl-testsuite) | Out of 9,668 files, both parsers accepted 8,514 and rejected 838. GHDL alone accepted 113, LeanVHDL alone accepted 96 and GHDL crashed on 107. |
| [VESTs compliant designs](VESTs/compliant.md) | Both tools reached the expected success report in 1,394 of 1,427 designs. |
| [VESTs analysis errors](VESTs/analysis-error.md) | Both rejected 1,438 of 1,472 designs. Both accepted 33 historical negatives under 2008 rules. Only LeanVHDL accepted the multidimensional alias in `tc177`. |
| [VESTs simulation errors](VESTs/simulation-error.md) | Both tools stopped in all 15 cases. LeanVHDL caught two during elaboration. |
| [VESTs configurations](VESTs/configurations.md) and [paired files](VESTs/file-execution.md) | Both tools reached all 10 configuration success reports and 177 of the 182 file reports. Both rejected three designs and lacked producer output for two more. |
| [NUMERIC_STD](IEEE/ieee.md) and [NUMERIC_BIT](IEEE/ieee-bit.md) | Of 458 configurations, both reached 188 success reports, stopped at 86 matching assertions and rejected 184 during analysis. |
| [Adapted NUMERIC_STD](IEEE/ieee-length.md) and [NUMERIC_BIT](IEEE/ieee-bit-length.md) | Repeating those 184 cases with a typed parameter gave 114 shared success reports and 70 matching assertion stops. |
| [IEEE package workers](README.md#ieee-package-tests) | All 104 unsigned, 98 fixed-point, 169 floating-point and 89 real and complex math cases matched GHDL. The [additional experiments](IEEE/exploratory.md) include a separate run of part of the same fixed-point bench. |

Of the 559 VESTs rows with different result labels, 537 are shared
rejections. LeanVHDL reports an input error and the GHDL driver groups
these errors under analysis. The [language decisions](../VHDL2008StandardVsGHDL.md)
explain the alias rule and the [33 historical negatives](../VHDL2008StandardVsGHDL.md#historical-negatives-accepted-under-vhdl-2008).

## Follow-up checks

The [rule table](RuleCoverage.md) links the 109 topics with code in the
inventory to executable cases. All except the final two rows use the
native test library. Those two use a separate OpenSSL host. The clause numbers
refer to the [2008 edition](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=9).

| Clause | Failure or question | What the regression establishes |
| --- | --- | --- |
| [4.7](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=44) | The frontend accepted a function body in the declaration of a package. | [`designGrammar`](../LeanVHDLTest/Frontend/Parser.lean) rejects that placement and accepts the declaration and body in their separate regions. |
| 5.3, 10.6 | A field could lose its index labels or accept a matrix of the wrong shape. | [Composite bounds](../LeanVHDLTest/Simulation/CompositeBounds.lean) checks nonzero ranges, nested words, records and equal-sized matrices with distinct dimensions. |
| [5.5.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=69) | The parser allowed `file of real_vector(0 to 3)`. | [Use a named subtype](../LeanVHDLTest/Frontend/Parser.lean) for a constrained element. |
| [6.4.2.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=81), 14.4 | Reports from a bound function disappeared, or the function ran again at each use of a named constraint. | [`boundEffects`](../LeanVHDLTest/Simulation/Language.lean) distinguishes aliases, array types, inline constraints and separate declarations. [GHDL differs on the grouped form](../VHDL2008StandardVsGHDL.md#declaration-effects-and-source-directives). |
| 6.5.7.2 | A generic type lost the index constraint on `std_logic_vector(7 downto 0)`. | [Generic type checks](GHDL/GenericTypes.md) cover bound direction, matrices, record fields and scalar ranges. The [four-bit reversal](../LeanVHDLTest/CircuitIR/Synthesis.lean) checks every binary input through simulation and CircuitIR. |
| 6.5, 10.7 | A procedure could evaluate an actual’s index twice. | [Procedure tests](../LeanVHDLTest/Simulation/CompositeBounds.lean) count index evaluations and verify the element changed after a wait. |
| 9.2.8 | LeanVHDL reported an ambiguous RAM bound for `0 to 2 ** address_bits - 1`. | [Exponent types](GHDL/Powers.md) check the built-in profile, changes to a signal exponent and a user-defined overload. |
| 9.2, 10.13 | Function results could lose their bounds or skip a length check before comparison. | [Function tests](../LeanVHDLTest/Simulation/CompositeBounds.lean) slice the result and check that an invalid return fails at initialization. |
| [13.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=209) | A file containing only trivia passed as a design. | [Empty, comment-only and directive-only files](../LeanVHDLTest/Frontend/Parser.lean) fail. Lexing still preserves the trailing trivia. |
| 14.4 | A failed file operation hid an earlier stopping report in the same function. | [`initializerInterruption`](../LeanVHDLTest/Simulation/Language.lean) stops at the report and keeps the first file record. With stopping disabled the missing file produces NAME_ERROR. The cutoff is a simulator setting. |
| 14.4, 14.6 | A record field bound ran once per object. A local range ran once per use in a call. | [`activationBounds`](../LeanVHDLTest/Simulation/Language.lean) checks a single field evaluation, a fresh range per recursive frame and the lengths after each return. Both tools report `3, 2, 1, 0, 1, 0`. |
| 15.11 | Vendor instructions require a valid identifier and graphic payload. | [Directive tests](../LeanVHDLTest/Frontend/Directives.lean) check extended names, mixed case, line endings, byte offsets and quoted text. |
| 16.2.4 | LeanVHDL rejected a sensitivity list containing a bit of a delayed vector. | [Delayed signals](GHDL/Scheduling.md) keep per-element histories and share the transport queue for the entire value. |
| 24.1 | Earlier builds rejected every PROTECT line. | [Native tests](../LeanVHDLTest/Frontend/Directives.lean) check author input, transport, metadata, access denial, nested envelopes and read/write permissions in mixed designs. [OpenSSL tests](../tools/protect/Test.lean) check an independent AES vector, direct and wrapped keys, and missing or invalid signatures. |

## Reviewing the file listings

A file listing can succeed even when a design fails analysis. Of the 113
files accepted only by `ghdl -f --std=08`, 97 contain PSL constructs,
including the four `issue2116/psl0*` inputs. We ran `ghdl -a --std=08`
on the other 16 individually, each with a fresh work directory.

| Inputs | Files | Result of GHDL analysis |
| --- | ---: | --- |
| `issue2070/crash47*`, `issue2116/attr13` and `attr16`, `issue2768/bad_inter` | 5 | Rejected. Earlier type or declaration errors can hide the malformed target. |
| `issue2116/sign01` and `sign02`, `issue2613/mre` | 3 | Rejected the misplaced signature or non-signal target. |
| `issue470/e`, `issue864/mwe` and `mwe2` | 3 | Rejected a type in a protected interface or an invalid configuration. |
| `tc1283`, `tc1353`, `tc2561` | 3 | Rejected all three VHDL-93 negative cases in 2008 mode. |
| `tc2854` and `tc2861` | 2 | Accepted the historical colon delimiters for based literals. [§15.5.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=244) requires number signs. |

The reverse comparison found the three parser errors described above.
For the remaining VESTs files that only LeanVHDL parses, the
[analysis-error results](VESTs/analysis-error.md) distinguish delayed rejection
from success. [`tc1735`](VESTs/compliant.md) is a separate concurrent assertion
case. The [GHDL notes](../VHDL2008StandardVsGHDL.md) explain the BOOLEAN prefix.

## Findings from the first review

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

- The [rule table](RuleCoverage.md) gives examples for each implemented topic.
  A rule may have additional conditions or interact with other clauses.
  For example, the recursive array test does not exhaust combinations of
  generic packages, nested subprograms and protected receivers.
- An [active simulation](../LeanVHDL/Simulation.lean) can stop in an initializer.
  Constructing a checked design for later replay requires elaboration to
  finish. Analysis still precedes either operation.
- [Protected simulation](../ImplementationNotes.md#protected-designs) needs a
  trusted host. [Viewport checks](../LeanVHDL/Simulation/Viewport.lean)
  cover aliases, shadowing, external signal names, procedure arguments
  and port maps. They include an initializer that reads a child’s signal
  with the same name as a restricted signal in the parent. The runner
  exposes no objects to a debugger. The OpenSSL tests
  do not cover third-party key stores, license servers or other vendors'
  encrypted designs.
- The [last full run](runs/systems.json) covered all groups listed in
  [Statistics](Statistics.md). The [subsequent local run](runs/port-conversions.json)
  refreshed all local comparisons. The [port bounds review](runs/port-bounds.json)
  then updated the language rows only. A fresh `all --verify` compares their outcomes
  and diagnostic text with the published snapshots. PSL and VHPI remain outside scope.
