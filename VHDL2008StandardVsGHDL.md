<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# VHDL-2008 and GHDL in LeanVHDL

LeanVHDL targets [IEEE Std 1076-2008][lrm]. We use GHDL as an optional
independent check. **✓ marks the behavior LeanVHDL implements.** When the
standard leaves a choice open, the table identifies our convention explicitly.

These observations apply to GHDL 6.0.0 (`e589c698c`, LLVM 22.1.0) with
`--std=08`. A parser or linker failure describes what happened in that build.
It does not establish a language restriction.

## Timed simulation

| Case | VHDL-2008 | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| Postponed `wait until rising_edge(clk)` followed by another delta | The event satisfies the wait. The process executes once after settlement, even if the condition has since become false. [§10.2][wait] and [§14.7.5.3][cycle] | The observer skips both scheduled writes. | ✓ Follow VHDL-2008. Remember the successful wait and sample the settled signals. |
| Initial value of `s'transaction` | The initial bit is unspecified. [§14.7.5.2, note 1][initial] | Starts at `'1'` in the fixture. | ✓ LeanVHDL convention. Start at `'0'` and compare toggle times across simulators. Both initial values are permitted. |

### Why the postponed wait matters

In the [postponed edge fixture](LeanVHDLTest/Examples/LeanFiles/Scheduling/Postponed.lean#L51), the clock
rises at 2 ns. The wait succeeds in Δ0. The assignment `stage <= clk` takes
effect in Δ1 at the same physical time. The postponed process now reads
`stage = '1'` and `clk'event = false`. It schedules both observations for 3 ns.

| Signal at 3 ns | LeanVHDL | GHDL 6.0.0 |
| --- | --- | --- |
| `captured` | ✓ `'1'` | Remains `'0'` |
| `edge_now` | ✓ `false` | Remains `true` |

Replacing the wait with `wait until clk'event and clk = '1'` reproduces the
discrepancy. With `wait on clk`, `wait until clk = '1'` or `wait for 2 ns`,
both simulators produce both writes. This points to a GHDL issue with an
event condition that expires before postponed execution.
[Postponed.lean](LeanVHDLTest/Examples/LeanFiles/Scheduling/Postponed.lean)
uses the unconditional wait to demonstrate sampling order separately.

In [Attributes.lean](LeanVHDLTest/Examples/LeanFiles/Scheduling/Attributes.lean),
both simulators toggle the transaction bit at 2, 4 and 8 ns. The write at
4 ns repeats the current value. It still counts as activity. Code that needs
to detect every transaction can wait on `line'transaction` without assuming
which level comes first.

## Analysis and elaboration

Each row links to one fixture in the optional concurrent suite. The fixture
names also work as filters for the comparison runner.

| Fixture | VHDL-2008 | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| [inertial input name](LeanVHDLTest/Differential/HierarchyCases.lean#L375) | An input association can use `inertial x`. [§6.5.6.3][ports] | Parser rejects `inertial`. | ✓ Accept the signal expression and create the implicit assignment. |
| [inertial input constant](LeanVHDLTest/Differential/HierarchyCases.lean#L383) | The same rule allows `p => inertial '1'`. [§6.5.6.3][ports] | Parser rejects `inertial`. | ✓ Accept the literal and create the implicit assignment. |
| [configuration generate index outside](LeanVHDLTest/Differential/HierarchyCases.lean#L447) | The selected index must belong to the generate range. [§3.4.2][config] | Accepts `g(3)` for `0 to 2`. | ✓ Reject the out-of-range index. |
| [configuration empty block index outside](LeanVHDLTest/Differential/HierarchyCases.lean#L449) | The index constraint also applies to an empty block configuration. [§3.4.2][config] | Accepts `g(3)` for `0 to 2`. | ✓ Reject the index even without a nested binding. |
| [direct entity forward architecture](LeanVHDLTest/Differential/HierarchyCases.lean#L517) | A direct instance can select an architecture available at elaboration. [§11.7.1][direct] | The LLVM build fails to link the later architecture. | ✓ Accept the instance. Its entity is already analyzed and its architecture is available at elaboration. |
| [concurrent null waveform rejected](LeanVHDLTest/Differential/HierarchyCases.lean#L633) | A concurrent assignment cannot contain an explicit null waveform element. [§11.6][concurrent] | Accepts `q <= guarded null`. | ✓ Reject the concurrent assignment. |
| [two undriven output ports](LeanVHDLTest/Differential/HierarchyCases.lean#L637) | Each associated output port is a source. An unresolved signal can have at most one. [§6.4.2.3][sources] | Accepts two undriven outputs connected to one `bit`. | ✓ Reject the multiple sources even when neither output is assigned. |
| [two unbound output ports](LeanVHDLTest/Differential/HierarchyCases.lean#L645) | The output ports of component instances count as sources. [§6.4.2.3][sources] | Accepts two unbound outputs connected to one `bit`. | ✓ Reject the multiple sources even when the components are unbound. |

## IEEE logic conversions

| Case | VHDL-2008 package | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| [Scalar `TO_UX01`](LeanVHDLTest/Standard/Logic.lean) with a static `'U'` | The [conversion table](LeanVHDL/Standard/VHDL2008/IEEE/StdLogic1164.lean#L1035) preserves `'U'`. | The LLVM build aborts with `unhandled (static) function: IIR_PREDEFINED_IEEE_1164_TO_UX01_LOG`. | ✓ Evaluate the lookup and return `'U'`. |

The `vectors` bench keeps `to_ux01(std_ulogic'('U'))` in its assertions.
For the GHDL comparison, declare `variable u : std_ulogic := 'U'` in the
process and use `to_ux01(u)`. Both runs then pass the assertions and
produce the same 18 reports.

In this revision the [static evaluator](https://github.com/ghdl/ghdl/blob/e589c698c/src/synth/synth-vhdl_eval.adb#L3155-L3166)
handles vector `TO_UX01` overloads. The scalar overload reaches its
[unhandled-function branch](https://github.com/ghdl/ghdl/blob/e589c698c/src/synth/synth-vhdl_eval.adb#L3640-L3645).
A variable operand avoids that constant-folding path.

## Named associations in signed conversions

[IEEE 1076-2008 §6.5.7][lrm] associates each named actual with its formal.
The selected [TO_SIGNED declaration](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean)
takes `ARG : INTEGER` and `SIZE : NATURAL`. In GHDL 6.0.0 LLVM, reversing
the named arguments swaps the value and width during constant folding.

The [`namedOrder` bench](LeanVHDLTest/Standard/Numeric.lean#L289) runs the
first four calls with `variable n : integer := 6`. The
[`negativeOrder` bench](LeanVHDLTest/Standard/Numeric.lean#L310) isolates
the last call so the compiler crash cannot hide the earlier results.

| Call | VHDL-2008 | GHDL 6.0.0 LLVM | LeanVHDL decision |
| --- | --- | --- | --- |
| `to_signed(6, 4)` | 6 in four bits | `0110` | ✓ `0110` |
| `to_signed(arg => 6, size => 4)` | 6 in four bits | `0110` | ✓ `0110` |
| `to_signed(size => 4, arg => n)` | 6 in four bits | `0110` | ✓ `0110` |
| `to_signed(size => 4, arg => 6)` | 6 in four bits | `000100` (4 in six bits) | ✓ `0110` |
| `to_signed(size => 4, arg => -5)` | −5 in four bits | Analysis aborts with `CONSTRAINT_ERROR` at `synth-vhdl_eval.adb:642` | ✓ `1011` |

### Why these results differ

The static evaluator receives the two constant arguments in source order.
The [GHDL dispatch for TO_SIGNED](https://github.com/ghdl/ghdl/blob/e589c698c/src/synth/synth-vhdl_eval.adb#L2976-L2979)
uses its first parameter as the integer and the second as the width.
With `SIZE` written first, the positive example therefore converts 4 to
six bits. In the negative example the same reversal supplies −5 as
the width. [Line 642](https://github.com/ghdl/ghdl/blob/e589c698c/src/synth/synth-vhdl_eval.adb#L637-L649)
converts that width to the index type and fails before allocating a vector.

Changing only `ARG` from the literal `6` to the variable `n` bypasses
constant folding and restores the correct result. LeanVHDL's
[resolveActuals](LeanVHDL/ResolvedCore/Semantic/Analyze.lean) places each
actual into its formal slot before either evaluator sees the operands.

Run `lake exe ghdl_tests numeric` to reproduce both cases. The runner
checks LeanVHDL's values even when GHDL aborts. It recognizes only the
observed four reports and the specific negative-width diagnostic on 6.0.0.
A GHDL release that computes both values correctly passes normally.

### Diagnostic timing

The [streams bench](LeanVHDLTest/Standard/Numeric.lean) also converts 7 to
three signed bits and 16 to four unsigned bits. Both implementations warn
and return `111` and `0000`. GHDL folds these literal calls and warns
during analysis. The LLVM backend repeats the same warnings at the same
source positions during `--elab-run`. The runner counts each such compiler
warning once and retains every runtime assertion. LeanVHDL executes the calls in the process at 0 fs and
records the warnings at their source locations. The comparison checks the
messages across both phases. Elaboration-only warnings have no simulation
trace in LeanVHDL.

## TEXTIO and REAL arithmetic

The [`realOutput` test](LeanVHDLTest/Standard/TextIO.lean) writes the sum
of two REAL literals with the default `DIGITS` parameter. The second
record checks a literal with 17 significant digits.

| Case | VHDL-2008 | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| `write(row, 0.1 + 0.2)` | [§5.2.5][real] describes floating-point approximations. [§16.4][textio] covers TEXTIO formatting. | Prints `3.0000000000000004e-1`. | ✓ Evaluate the sum as an exact rational and print `3.0e-1`. |
| Failed `READ` with GOOD in [`badInput`](LeanVHDLTest/Standard/TextIO.lean) | [§16.4][textio] leaves VALUE undefined. GOOD is false and the input line stays unchanged. | The INTEGER destination receives `integer'left`. | ✓ Copy out the default of the OUT formal. Testbenches should use VALUE only after a successful read. |

The distinction in the first row arises before formatting. Both implementations print
`3.0e-1` for the literal `0.3`. LeanVHDL keeps decimal values exact until
formatting and uses up to 17 significant digits for default REAL output.
This is a simulator choice. Tests that require a fixed number of decimal
places can supply `DIGITS` explicitly.

## Comparing hierarchy listings

The [hierarchy runner](LeanVHDLTest/Differential/Hierarchy.lean) adjusts two
counts so that the printed tree and the elaborated model describe the same
objects. These adjustments affect reporting only.

| Case | GHDL tree | LeanVHDL comparison |
| --- | --- | --- |
| [Null generate range](LeanVHDLTest/Differential/HierarchyCases.lean#L270) | Prints a placeholder for the loop. | ✓ Count zero elaborated iterations. |
| [Input port expression](LeanVHDLTest/Differential/HierarchyCases.lean#L152) | Omits the implicit association process. | ✓ Keep the process in the model and omit it from the visible process count. |

## Rechecking a decision

Run the native regressions with `lake test`. With GHDL installed, run the
[optional comparisons](LeanVHDLTest/Differential/README.md) or select a
specific fixture.

```sh
lake exe ghdl_tests numeric
lake exe ghdl_tests concurrent
lake exe ghdl_tests concurrent --filter "inertial input name"
lake exe ghdl_tests timed
lake exe ghdl_tests timed --filter "postponed edge"
lake exe ghdl_tests timed --filter attributes
```

The recorded hierarchy run gave 91 direct comparisons and eight independent language
checks. The runner always checks the Lean result. It recognizes only the
listed fixture and observed GHDL outcome together. When that outcome changes,
the ordinary comparison applies again.

The [timed suite](LeanVHDLTest/Differential/Timed.lean) reproduced both
observations on the LLVM build identified above. Thirteen of 15 fixtures
matched exactly. The transaction indicator had opposite polarity at every
sample and identical transition times. The remaining fixture showed the
two missing postponed writes.

The [comparison rules](LeanVHDLTest/Differential/Histories.lean) recognize
those two absent writes together only on GHDL 6.0.0 with the expected clock,
stage and Lean outputs. If the simulator produces both expected writes, the
fixture passes as an ordinary match. A partial write or the same discrepancy
on another release requires review. The [native test](LeanVHDLTest/Simulation/Scheduling.lean)
checks the order of the deltas at 2 ns, which the settled VCD cannot show.

When adding a difference, record the smallest reproducer, GHDL version and
backend, the relevant clause, the observed result and a checked LeanVHDL
decision. Recheck the fixture before retiring an exception.

[lrm]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf
[real]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=56
[textio]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=287
[config]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=30
[sources]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=83
[ports]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=94
[wait]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=161
[concurrent]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=190
[direct]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=191
[initial]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=236
[cycle]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=237
