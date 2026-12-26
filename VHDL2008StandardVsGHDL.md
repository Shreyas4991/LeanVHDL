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

The [test index](tests/README.md) lists both tools’ observations and
links to the [reproduction commands](ImplementationNotes.md#test-reports).
The tables below explain the language rules behind those results.
The [three-way tests](tests/NVC/README.md) include a separate list of
[disagreements between GHDL and NVC](tests/NVC/Differences.md).

## Predefined minimum and maximum

The [test designs](LeanVHDLTest/Standard/Extrema.lean) exercise the
[scalar profiles in §5.2.6](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=56)
and the [array profiles in §5.3.2.4](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=64).
The [three-way report](tests/NVC/Extrema.md) records each outcome.

| Design | GHDL 6.0.0 LLVM | NVC 1.23.1 | LeanVHDL decision |
| --- | --- | --- | --- |
| `namedExtrema` | Rejects `minimum(r => 3, l => 7)`. Reordering the named arguments also fails. | Returns 3. | ✓ Bind the scalar parameters by their declared names L and R. |
| `namedReduction` | Rejects `maximum(l => a)`. | Reports no formal L. | ✓ Bind L to the array and return 7. |
| `constantExtrema` | The [static evaluator](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-evaluation.adb#L2695-L2699) raises an internal error during analysis. | The assertion on the range of the maximum fails. | ✓ Preserve the selected operand’s bounds. |
| `variableExtrema` | Returns left bounds 3 and 7. | Returns 3 and 3. | ✓ For equal elements, select the right operand for the minimum and the left operand for the maximum. |
| `sliceExtrema` | Analysis succeeds. LLVM translation crashes at [trans.adb:1468](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans.adb#L1468). | Returns 3. | ✓ Reduce only positions 2 and 1 of the descending vector `(1, 3, 5)`. |

In the constant and variable tests, both arrays contain `(3, 5)`. The first has range `7 downto 6` and the
second has range `3 to 4`. Replacing the constants with variables avoids
GHDL’s static evaluation path. The two calls to `first` observe which
range survives each selection.

The slice case passes GHDL’s analysis-only command. Reducing the whole
vector and comparing the sliced elements directly both compile successfully.
The failure occurs when the compiler looks up type information for the
slice reduction during translation.

GHDL’s [declaration code](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_utils.adb#L400-L421)
assigns the identifiers L and R to parameters created by
[`Create_Anonymous_Interface`](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_utils.adb#L97-L131).
The function is marked visible, but its parameters retain
`visible_flag: false`. The semantic tree from `ghdl -s --std=08 -ds`
shows this for both the user-defined integer and the array reduction
in the positional controls. When a call names a parameter,
[GHDL looks it up](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_assocs.adb#L2568-L2597)
and [rejects invisible declarations](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_names.adb#L2082-L2099).
Positional calls bypass that lookup. Explicitly typing the integer
arguments does not change the result.

## Port bounds and nested generic packages

The [language report](tests/GHDL/Language.md) includes the constrained
controls and the invalid designs. The [resolver test](LeanVHDLTest/Simulation/PortBounds.lean#L315)
also checks the arguments inside the resolution function. With mixed
direct and converted connections, LeanVHDL used to present `01` and `10`
instead of the two child outputs `00` and `11`. Both pairs produce
`11` after OR. GHDL and LeanVHDL now agree on the inputs as well.

| Design | VHDL-2008 rule | GHDL 6.0.0 LLVM | LeanVHDL decision |
| --- | --- | --- | --- |
| [Output type mark](LeanVHDLTest/Simulation/PortBounds.lean#L62) | [§5.3.2.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=62) takes an open output's range from the conversion mark. | The [translator](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap5.adb#L738-L752) converts the actual bounds, giving `1 to 3`. | ✓ Use `7 downto 5` inside the child and associate by position. |
| [Input](LeanVHDLTest/Simulation/PortBounds.lean#L233), [inout](LeanVHDLTest/Simulation/PortBounds.lean#L95) and [linkage](LeanVHDLTest/Simulation/PortBounds.lean#L188) | [§5.3.2.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=62) uses the inward result and outward parameter subtypes. Both directions must determine identical open ranges. | [LLVM translation](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap4.adb#L3693-L3700) assumes an unbounded output needs an unbounded input. The scalar operand violates that assumption. [Conflicting ranges](LeanVHDLTest/Simulation/PortBounds.lean#L374) trigger the same crash. | ✓ Use the constrained profile. Reject `5 to 7` paired with `7 downto 5` even though both lengths are three. |
| [Missing parameter bounds](LeanVHDLTest/Simulation/PortBounds.lean#L369) | [§5.3.2.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=62) requires a range for each open dimension. | [The bounds lookup](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap5.adb#L728-L737) asserts `Can_Convert` after finding an unconstrained function parameter. | ✓ Diagnose the missing range during elaboration. |
| [Converted pad at startup](LeanVHDLTest/CircuitIR/Resolved.lean) | [§6.4.2.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=83) initializes the child's driver from its default. [§14.7.3.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=231) applies the outward conversion to that drive. | With the external source changing from `U` to `Z` at time zero, the bus still reads `UUUU` at 2 ns. Initializing the source to `Z` gives `ZZZZ`. | ✓ Keep the initial `ZZZZ` drive until the first rising edge. Resolve it with the external contribution as that contribution changes. |
| [One converted direction](LeanVHDLTest/Simulation/PortBounds.lean#L139) | [§6.5.7.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=96) checks type compatibility in each direction. | [The analyzer](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_assocs.adb#L2396-L2406) requires both conversions even for a same-type return path. | ✓ Allow a direct path when types agree. Check the caller and child values separately. |
| [Constrained linkage](LeanVHDLTest/Simulation/PortBounds.lean#L188) | [§6.5.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=89) limits access to linkage associations. Our reading of [§14.7.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=231) gives this port no value transfer. | A converter reports `linkage transfer` at initialization. | ✓ Check association and bounds without calling either function. |
| [Explicit inertial input](LeanVHDLTest/Simulation/PortBounds.lean#L273) | [§6.5.6.3][ports] introduces a signal assignment for `inertial bits(flag)`. | Parser rejects `inertial`. The constrained ordinary call passes. | ✓ Apply the extra delta only to the implicit assignment. |
| [Generic outer and inner](LeanVHDLTest/Simulation/Declarations.lean#L310) | [§§4.8–4.9](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=45) give each instance its own declarations and body. | [Origin registration](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_inst.adb#L88-L97) hits an assertion in `Set_Origin`. | ✓ Both specialized bodies see their own widths and private masks. |
| [Nongeneric outer](LeanVHDLTest/Simulation/Declarations.lean#L349) | The inner template retains the visibility of the body at its declaration site. | The analyzer reports an unhandled memory access error without a GHDL source location. The precise cause is undetermined. | ✓ Run both specializations. Reject a reference to a later private declaration in the companion test. |

The [converted pad bench](LeanVHDLTest/Differential/Resolved.lean)
reverses the four bits in each direction. The transceiver starts with
its outputs released. The external source drives `ZZZZ` after the first
delta. Both the event simulator and CircuitIR observe `ZZZZ` at 2 ns,
before the first rising edge. The sample register still contains `UUUU`.
[NVC 1.23.1](tests/NVC/Resolved.md) also reports `ZZZZUUUU` at that point.
All three simulators agree on the six samples in the released control.

To reproduce the diagnostic trace, give the two conversions separate
names and log each argument before returning it. GHDL 6.0.0 called the outward
function first with `ZZZZ`, then with `UUUU` after the inward function
received `UUUU`. No clock edge had changed the child's driver. Starting
the external source at `ZZZZ` removed the second pair of calls. This
isolates the discrepancy to initialization of the converted connection.
The first inward value reappears as an outward argument. The exact
implementation site in GHDL has not been identified.

In the same report, the [nested bus](LeanVHDLTest/CircuitIR/Synthesis/PortConversions.lean)
exposes a separate difference. All three tools agree on the resolved parent
line in all 81 cases. The conversion `flip(line)` reverses the two bits on the
return path. For input `U0`, the parent line is `UX`. LeanVHDL and GHDL read
`XU` through the child, while NVC reads `U0`. The child readback differs in
36 cases. The measurements isolate the differing signal, leaving the cause
inside NVC open.

Run `lake exe ghdl_tests resolved` to check both conditions. Only
`ZZZZUUUU` in Lean and `UUUUUUUU` in GHDL at the first observation of
the initially unknown external source count as this known difference.
The remaining five samples and all six samples of the initialized
control agree. A matching first sample also passes.

The [synthesis tests](LeanVHDLTest/CircuitIR/Netlist.lean#L172) also exercise
both one-sided associations on a two-bit signal. GHDL 6.0.0 rejects
`invert(q) => line` and `q => flip(line)` during analysis. With
[functions in both directions](LeanVHDLTest/CircuitIR/Synthesis/PortConversions.lean#L62),
GHDL and LeanVHDL agree on all four inputs. For the one-sided cases the
native tests check the parent and nested reader against explicit truth tables.

Both implementations reject converters with a `signal` parameter in the
[parameter-class tests](LeanVHDLTest/Simulation/Language.lean#L677).
LeanVHDL passes a sampled value to the converter. This is a conservative
interpretation of [§4.2.2.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=36) and
[§6.5.7.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=96). The latter specifies the parameter type
and arity without explicitly saying that the parameter must be a constant.
We keep this interpretation open for further review.

## Port conversions and time resolution

The [small examples](tests/ConformanceAudit.md#port-conversions-package-bodies-and-time-resolution)
failed in LeanVHDL at `e7f9fad`. They now pass in both simulators. Two
additional [index tests](LeanVHDLTest/Simulation/PortConversions.lean#L366)
trigger internal errors in the pinned GHDL analyzer.

| Design | VHDL-2008 rule | GHDL 6.0.0 LLVM | LeanVHDL decision |
| --- | --- | --- | --- |
| [Conversion on a port element](tests/ConformanceAudit.md#output-conversions) | [§6.5.7.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=97) allows individual named associations with complete, nonoverlapping coverage. | Converts `q(0)` to `true`. | ✓ Convert only the selected part. |
| [Impure output conversion](LeanVHDLTest/Simulation/PortConversions.lean#L253) | [§6.5.7.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=96) requires a matching unary function. [§14.7.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=231) defines the driving value. | Calls at 0, 2 and 4 ns, including a same-value transaction. | ✓ Preserve all three calls and skip unrelated updates at 1 and 3 ns. |
| [Time resolution](tests/ConformanceAudit.md#time-resolution) | [§16.5](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=289) exposes the current resolution through `STD.ENV.RESOLUTION_LIMIT`. | Returns 1 fs for this run. | ✓ Return the simulator's 1 fs time step independently of waveform display units. |
| [Same spelling in `high(q(q))`](LeanVHDLTest/Simulation/PortConversions.lean#L366) | Under [§12.3(n)](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=202) the child port is visible by selection in the formal part. We interpret the index expression as a use of the caller's directly visible constant. | Treats the second `q` as a signal, diagnoses a type mismatch and crashes in `eval_pos` on `IIR_KIND_INTERFACE_SIGNAL_DECLARATION`. Renaming only the constant to `low` works. | ✓ Bind the root to the port and the selector to the caller's constant. The crash establishes a compiler defect independently of the visibility interpretation. |
| [Generic index](LeanVHDLTest/Simulation/PortConversions.lean#L370) | [§6.5.7.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=97) requires a locally static formal name. A generic constant is globally static. | Correctly diagnoses the index, then crashes in `eval_pos` on `IIR_KIND_INTERFACE_CONSTANT_DECLARATION`. | ✓ Reject during analysis with a diagnostic at the formal. |

## Declaration effects and source directives

| Design | VHDL-2008 rule | GHDL 6.0.0 LLVM | LeanVHDL decision |
| --- | --- | --- | --- |
| [Initializer hiding](LeanVHDLTest/ResolvedCore/Semantic.lean) with outer `constant seed : integer := 3;` and local `variable other, seed : integer := SEED + 1;` | [§6.4.2.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=81) expands the group in order. Under [§§12.2–12.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=200), the second declaration hides the outer `seed` before the new one becomes visible. | Accepts the group and initializes both variables to 4. Rejects the equivalent separate declarations and the group with `seed` first. The difference depends on whether the first declarator hides the name used in the shared initializer. | ✓ Reject both orders and the separate self-reference. A preceding declaration can copy the outer value under a different name. |
| [`boundEffects`](LeanVHDLTest/Simulation/Language.lean), `signal r, q : bit_vector(width downto 0)` | [§6.4.2.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=81) expands the identifier list into separate object declarations. [§14.4](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=222) elaborates the subtype indication for each. | Calls the impure `width` once in the grouped form and twice in two separate declarations. | ✓ Call it twice in both forms. Both tools call it once if the bound is on a named subtype or array type. |
| [Vendor directive](LeanVHDLTest/Frontend/Directives.lean) before an entity | [§15.11](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=251) leaves vendor effects to the implementation. | Reports an unknown directive and exits 1 during analysis. | ✓ Preserve the line and continue. This is a tool choice. |
| [Author and recipient inputs](LeanVHDLTest/Frontend/Directives.lean) | [§24.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=444) distinguishes plaintext marked for encryption from data requiring an authorized key. | Executes the author input. On the encrypted input it reports a syntax error on the first base64 line. | ✓ Execute plaintext. Require an explicit provider before accepting encrypted input. Both ordinary command lines reject the ciphertext. |

GHDL's [parser](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-parse.adb#L4779)
attaches the subtype indication to the first object. Its
[analyzer](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_decls.adb#L1246)
marks later objects as references and reuses the already resolved initializer.
For `other, seed` it resolves `SEED + 1` while only `other` has entered
the region. The later `seed` gets that same expression. Putting `seed` first
or splitting the declarations forces lookup after the local `seed` has
hidden the outer constant, which explains the rejection.

For the bound calculation, the
[elaborator](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap3.adb#L2777)
skips the bound calculation for references. The two-line control above
isolates the effect of this sharing.

The [directive scanner](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-scanner.adb#L1481)
reports an error for an unknown tool. Its
[PROTECT handler](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-scanner-directive_protect.adb)
consumes one directive line, leaving the following encoded lines for
ordinary VHDL parsing.

## Bit strings, matching statements and object names

Run `lake exe ghdl_tests language` for the
[designs](LeanVHDLTest/Simulation/Language.lean) and compare the
[recorded outcomes](tests/GHDL/Language.md). Each assertion precedes the
completion report. The two simulators agree on ordinary binary selections,
signed and unsigned resizing, decimal expansion, function calls, indexed
aliases and the sampled attribute value.

| Design | [VHDL-2008][lrm] rule | GHDL 6.0.0 LLVM | LeanVHDL decision |
| --- | --- | --- | --- |
| [`1E1X"0"`](LeanVHDLTest/Simulation/Language.lean) | [§15.8](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=246) requires an integer width. The [§15.5.2 grammar](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=244) allows an exponent on a decimal literal, outside the integer production. | Accepts a ten-bit value. The [scanner](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-scanner-scan_literal.adb#L281-L294) evaluates the exponent before the [parser](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-parse.adb#L6957-L6974) uses the integer token as a width. | ✓ Reject the exponent. Both tools accept `10X"0"` and produce ten bits. |
| [`genericIndex`](LeanVHDLTest/Simulation/ArrayAssociations.lean) | [§§9.3.2 and 9.3.3.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=149) give the string literal the bounds of the corresponding positional aggregate. The index subtype supplies its left bound and direction. | [Create_Range_Subtype_From_Type](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-evaluation.adb#L500-L507) asserts local staticness. GHDL crashes with a generic left bound and a string literal, but works with a fixed bound or with three positional character literals. | ✓ Evaluate the generic in its instance. Both forms span 7 downto 5. |
| [`dynamicChoice`](LeanVHDLTest/Simulation/ArrayAssociations.lean) | [§9.3.3.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=148) allows a nonstatic range when the aggregate has just one association and one choice. | GHDL's [vector assignment code](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap7.adb#L3522-L3528) asserts that the range is locally static. The compiler crashes on `(1 to x'length => x)`. | ✓ Evaluate the range in the call frame and check that its length matches the actual vector. |
| [`dynamicTarget`](LeanVHDLTest/Simulation/ArrayAssociations.lean) | [§9.3.3.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=148) counts the elements in the vector value of a positional association. | GHDL's [destination check](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap7.adb#L4056-L4076) compares the actual target length with a static count. The five-bit assignment fails for both directions. A fixed five-bit target, five scalar associations and concatenation all pass. | ✓ Count the two scalars and the three elements of the actual argument. |
| [`nullFormal`](LeanVHDLTest/Simulation/PortConversions.lean) | [§14.7.3.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=231) applies the output conversion to the formal's driving value. | A null array converted to BIT aborts the generated executable (SIGABRT). Removing the assignment does not help. An unconverted null array and a converted one-element array both work. [Conversion setup](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap4.adb#L3769-L3785) asks for the first scalar and [propagation](https://github.com/ghdl/ghdl/blob/v6.0.0/src/grt/grt-signals.adb#L2787-L2797) indexes the first source. The empty array has none. The precise abort site is unconfirmed. | ✓ Reconstruct the empty array and drive the scalar conversion result. |
| [`qualifiedBound`](LeanVHDLTest/Simulation/Initialization.lean) | [§9.3.5](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=150) requires conversion to the subtype denoted by the qualification. | The [LLVM translator](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap7.adb#L5131-L5133) translates the operand without checking the qualifying subtype. GHDL accepts `small'(x)` when `x = 5` and `small` spans 0 through 4. A variable of subtype `small` catches the same input. | ✓ Check the qualification before the assignment to INTEGER. |
| [`changedResult`](LeanVHDLTest/Simulation/LanguageCalls.lean) | [§4.10](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=48) permits expansion of a name only when it still denotes the same declaration. | [GHDL compares resolved return types](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem.adb#L1451-L1463). The two [unconstrained subtype declarations](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_decls.adb#L1038-L1052) both denote INTEGER. The different result mark passes even though the same substitution on a parameter fails. | ✓ Reject a body returning `length` for a declaration returning `height`. Accept `work.limits.height` when it still denotes the original subtype. |
| [Scalar attribute prefix checks](LeanVHDLTest/Simulation/ScalarText.lean) | [§16.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=255) constrains the argument of IMAGE and POS, the result of VALUE and VAL, and both ends of a discrete step. | GHDL detects dynamic VAL, but completes the other 11 invalid cases. [Static evaluation](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-evaluation.adb#L3875-L3958) misses the prefix for POS, null-range VAL and REAL VALUE. At runtime [POS checks the result and discrete steps omit bounds](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap14.adb#L306-L398). [IMAGE and VALUE use the base type](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap14.adb#L967-L1079). | ✓ Reject all 12 invalid expressions. Check the prefix even if the destination allows the result. |
| [`functionPath`](LeanVHDLTest/Simulation/LanguageCalls.lean) | [§16.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=264) includes the declared parameter and result marks in subprogram paths. | [Path_Add_Element](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-evaluation.adb#L5457-L5469) handles procedure bodies but has no corresponding branch for a function body. The compiler crashes on a local variable's PATH_NAME. The procedure control passes. | ✓ Report `:bench:inc[natural return integer]:n`. |
| [VESTs tc2854 and tc2861](tests/VESTs/compliant.md) | [§15.5.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=244) specifies number signs around the based digits. The VHDL-93 replacement-character rule is absent. | The [numeric scanner](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-scanner-scan_literal.adb#L135-L148) still allows two colons in 2008 mode. Both cases reach their VHDL-93 success reports. | ✓ Reject `16:FF:` and accept `16#FF#`. |
| [VESTs tc1010](tests/VESTs/compliant.md) | [§14.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=213) leaves top-level interface associations to the implementation. | The upstream last-entity rule runs the child `ent_a` with no bindings for its physical and string generics. GHDL allows this top. Both tools pass with the enclosing entity `ent` and its explicit map. | ✓ Require actuals or defaults at the root. Keep the upstream top in the report. This difference is implementation defined. |
| [`writeFormat`](LeanVHDLTest/Simulation/ScalarText.lean) | [§16.4](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=285) declares a three-argument WRITE with a STRING format. | The [package](https://github.com/ghdl/ghdl/blob/v6.0.0/libraries/std/textio.vhdl#L144-L150) only declares the REAL overload with justification, width and digits. Both named and positional FORMAT calls fail analysis. | ✓ Accept both forms and use the same renderer as formatted TO_STRING. |
| [`realExponent`](LeanVHDLTest/Simulation/ScalarText.lean) | [§5.7](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=76) requires a signed exponent in default REAL output. §16.2 allows IMAGE to omit the exponent. | [TO_STRING reuses IMAGE](https://github.com/ghdl/ghdl/blob/v6.0.0/src/grt/grt-images.adb#L159-L160). Its [formatter](https://github.com/ghdl/ghdl/blob/v6.0.0/src/grt/grt-fcvt.adb#L1103-L1121) omits a zero exponent and a positive sign. Both WRITE and TO_STRING produce `1.0e1` for 10.0. | ✓ Emit `1.0e+1` and retain the compact spelling for IMAGE. |
| `octal` | §15.8 repeats a character outside the specified digit set. The element type determines legality. | The [scanner](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-scanner.adb#L581-L594) rejects the 8 in `O"8_z"` before checking the target type. | ✓ Accept `"888zzz"` for STRING. BIT_VECTOR cannot contain these characters. |
| `weak` | §10.9 uses predefined matching equality. | The [scalar path](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap8.adb#L2102-L2139) uses ordinary discrete dispatch and takes `others`. | ✓ Match `'H'` with `'1'` in `case?`. Ordinary `case` distinguishes the two values. |
| `matching` | §§10.6 and 10.9 give matching selected variable assignment the semantics of matching case. | [Variable assignment lowering](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-canon.adb#L1365-L1404) constructs a case without propagating the matching flag. The last assertion observes 0. | ✓ Assign 1 immediately for `"H0"` matched against `"1-"`. |
| `cases` | §10.9 permits BIT_VECTOR and preserves ordinary binary equality. | The [array comparison selector](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap8.adb#L1915-L1920) requests STD_ULOGIC array matching. The compiler fails an assertion at `trans-chap7.adb:5772`. | ✓ Select the exact `"01"` branch. |
| `external` | §§6.6.2 and 8.7 allow an alias of an already elaborated signal. | The generated executable aborts even for a root signal. Running it directly returns 134 without a diagnostic. | ✓ Write through the alias and observe the change in the selected child and generate instances. |
| `packagePaths` | §8.7 permits a package pathname and an equal-length array view with different index bounds. | Elaboration reports a null access before the process executes. | ✓ Map by position. Writing index 2 of the ascending view changes index 1 of the descending signal. |
| `resolution` | §§4.6 and 6.3 permit nested resolution indications for arrays of records. | The LLVM compiler calls [Get_Kind](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-nodes.adb#L858-L864) on a null node. | ✓ Bind each field by declaration and resolve the three leaf bits at initialization and again when both sources update. |
| [`groups`](LeanVHDLTest/Simulation/Declarations.lean) | §§6.10 and 7.2 allow attributes on groups. | `sem_user_attribute` fails internally on a group declaration even when every class has at least one constituent. | ✓ Read back the integer specified for the group. |
| `emptyTail` | §6.9 allows zero or more occurrences of the final boxed entity class. | Without attributes, the compiler diagnoses too few constituents for `(signal, signal <>)` supplied one signal. | ✓ Accept the group with no repeated members. |
| `rebound` | §7.3.3 matches generic names in a default map before checking ports against their actual types. | The default port map rejects the ports of two interfaces with a type parameter T, including with explicit `generic map (t => t)`. | ✓ Resolve both instances with BIT, use the configured entity for the named instance and retain the sibling's default binding. |
| [VESTs tc177](tests/VESTs/analysis-error.md) | §6.6.2(c)(2) allows a composite alias with matching elements for each index range. | The [analyzer](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_decls.adb#L1721-L1728) still applies the VHDL-93 restriction to one dimension. | ✓ Accept the alias. A native regression writes through both indices and checks the original element. |
| [VESTs tc489](tests/VESTs/compliant.md) | §6.6.2(c)(3) requires identical bounds and direction for a scalar alias with an explicit subtype. | The [scalar alias branch](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap4.adb#L1979-L1992) takes the address without checking the subtype. The historical test reports success. | ✓ Reject the INTEGER alias of an INTEGER range 1 to 20 field. The REAL field is similarly constrained. |

The controls narrow down the differences. Replacing the selected variable
assignment with an equivalent vector `case?`, or replacing its pattern with
the exact value `"H0"`, makes GHDL reach completion. Both signal assignments
pass before the variable assertion. The BIT_VECTOR compiler failure remains
when the scalar cases and the user overload of `"?="` are removed. A separate
scalar design reproduces the weak-level failure without that overload.

The external-name failures are observations of the generated program.
Removing the child and generate hierarchy still reproduces the signal alias
abort. The two failures provide no reference values for the external names.

## Attribute on a concurrent assignment label

The [sharing_demo fixture](LeanVHDLTest/CircuitIR/Synthesis/Optimization.lean)
applies a Boolean `dont_touch` attribute to `spare`, the label of an unused
concurrent signal assignment. All four Verilog comparisons use the original
annotated VHDL.

| Test | VHDL-2008 | GHDL 6.0.0 LLVM | LeanVHDL |
| --- | --- | --- | --- |
| `attribute dont_touch of spare : label is true;` | [`7.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=109) allows user attributes on labels. [`11.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=183) implicitly declares the label at the start of the enclosing declarative part. [`11.6](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=188) permits a label on this assignment. | Internal error during analysis. No simulation samples. | ✓ Accept the specification and carry its declaration ID through elaboration. |
| Remove only that specification | The design never reads the attribute, so the control has the same simulation behavior. | All eight input vectors agree. | ✓ Keep the protected driver in the original RTL. This synthesis policy belongs to LeanVHDL. |

The failure reproduces on a single labeled `bit` assignment. GHDL's
`get_entity_class_kind` cannot handle `IIR_KIND_CONCURRENT_SIMPLE_SIGNAL_ASSIGNMENT`.
Applying the attribute to an explicit process label succeeds. The
[comparison runner](LeanVHDLTest/Differential/Synthesis.lean) always tries
the original first. Only the matching internal error on this fixture
triggers the separate control. Run `lake exe ghdl_tests synthesis` to
repeat the comparison.

## Uninitialized storage in synthesis comparisons

The [synthesis comparisons](LeanVHDLTest/Differential/Synthesis.lean)
use initialized storage and require exact output vectors. In a separate
power-up check, two cascaded transparent latches and two flip-flops had
uninitialized `std_logic` outputs. The enable, clock and reset all started
low. Both VHDL simulators reported `UUUU`. CircuitIR reported `XXXX` because
its binary state model has one unknown value. The generated Verilog left
those registers uninitialized. Verilator 5.052 in its default two-state
run reported `0000`. All 49 defined output bits across 15 samples matched.

This difference comes from the state encodings. GHDL and LeanVHDL agree
on the VHDL result. A zero in this Verilator run gives no guarantee about
power-up state in hardware. Use reset or load the cells before comparing
binary outputs when a design depends on an initial state.

## Zero divisors in synthesis comparisons

The [wide arithmetic fixture](LeanVHDLTest/CircuitIR/Synthesis.lean)
exhausts the 56 pairs of three-bit words with a nonzero divisor. For
input `111000`, both LeanVHDL simulation and GHDL with
`--assert-level=error` reported the NUMERIC_STD division-by-zero
assertion and exited with status 1. CircuitIR's sampled evaluation
returned `000000000000XXXXXXXXXXXXXXX`. The two six-bit products remain
defined. The quotient, remainder and modulus results are unknown.
This input tests the error path separately from the binary comparisons.
The [word operation contract](LeanVHDL/CircuitIR/Netlist/README.md#word-operations)
requires defined divisors for hardware comparisons.

## Exponents in memory bounds

| Case | VHDL-2008 | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| [RAM depth](LeanVHDLTest/Examples/LeanFiles/AsyncFIFO/Design.lean) given by `2 ** address_bits` | [§9.2.8](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=144) gives the predefined operator an `INTEGER` exponent. [§9.3.6](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=152) governs implicit conversions. | Accepts the `POSITIVE` generic. | ✓ Fixed LeanVHDL. Keep the universal base and resolve the exponent as `INTEGER`. |
| [Distinct exponent type](LeanVHDLTest/Simulation/Powers.lean) | A new integer type has a different identity. A visible user overload can accept it. | Rejects the built-in call and accepts the declared overload. | ✓ Require the appropriate operator profile. |

LeanVHDL previously required both operands of a universal power to have
universal types. With a typed exponent that interpretation failed, so
several conversions of the base appeared possible. The resulting ambiguity
prevented analysis of the RAM declaration. Both tools now agree on the
[exponent tests](tests/GHDL/Powers.md) and the [FIFO runs](tests/GHDL/ClockDomains.md).

## Timed simulation

| Case | VHDL-2008 | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| Postponed `wait until rising_edge(clk)` followed by another delta | The event satisfies the wait. The process executes once after settlement, even if the condition has since become false. [§10.2][wait] and [§14.7.5.3][cycle] | The observer skips both scheduled writes. | ✓ Follow VHDL-2008. Remember the successful wait and sample the settled signals. |
| Initial value of `s'transaction` | The initial bit is unspecified. [§14.7.5.2, note 1][initial] | Starts at `'1'` in the fixture. | ✓ LeanVHDL convention. Start at `'0'` and compare toggle times across simulators. Both initial values are permitted. |
| Unchanged bit of `x'delayed(1 ns)` | An event on the vector schedules a transport assignment to every bit. [§16.2.4][delays] | The unchanged bit stays inactive. An explicit transport assignment works. | ✓ Record activity on every bit and events only on changed bits. |
| Bounds of a delayed vector or slice | The delayed signal has the subtype of its prefix. Array attributes apply to it. [§16.2.3][arrayattrs] and [§16.2.4][delays] | Rejects `'length` on the delayed vector. Bounds on a slice trigger an internal assertion. | ✓ Retain the bounds and direction, including zero length. |
| Previous value of a slice | `'last_value` uses the value just before the most recent event on the selection. [§16.2.4][delays] | LLVM translation fails even for a slice of the explicit copy. | ✓ Reconstruct the previous slice from the selected scalar histories. |
| Field of a delayed record | The result is a signal of the same record subtype. [§16.2.4][delays] | Analysis fails on the field selection. The explicit copy works. | ✓ Select the original field positions in the delayed history. |
| Delaying an empty slice | A null array has no scalar elements. Its delayed value retains that shape. [§16.2.4][delays] | Elaboration reports a null access. Taking an empty slice after the delay works. | ✓ Keep the subtype and allocate zero history slots. |

### Why selection order matters

The [activity checks](LeanVHDLTest/Simulation/Delayed.lean) start with
`x(5 downto 4) = "00"` and change it to `"10"` at 1 ns. At 2 ns bit 4
of the delayed vector is still zero, so it has no event. It is active
because the assignment updated both bits. Delaying bit 4 alone produces
no assignment at 2 ns. Both simulators distinguish activity from an event
on the explicit transport copy. In GHDL 6.0.0 the
[implicit process](https://github.com/ghdl/ghdl/blob/v6.0.0/src/grt/grt-signals.adb#L3252-L3267)
tests the individual source bit for an event before queuing a transaction.

The [comparison table](tests/GHDL/Scheduling.md) counts each design once.
The following reductions separate failures that overlap in one design.

* The [array prefix check](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_names.adb#L3611-L3657)
  omits delayed signals. Selecting a record field instead reaches
  [`sem_selected_name`](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_names.adb#L2549)
  with an unhandled `IIR_KIND_DELAYED_ATTRIBUTE`.
* Waiting on the slice and reading it work. Keeping only `'left` on
  the delayed slice reproduces `no field Parent` during analysis.
  Keeping only `'last_value` passes analysis and fails in
  [translation of the prefix type](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap14.adb#L746-L758).
  The explicit transport copy triggers the same translation failure.
* Removing the length checks exposes a separate elaboration failure on
  `x(4 downto 5)'delayed(1 ns)`. The opposite order,
  `x'delayed(1 ns)(4 downto 5)`, reads as an empty vector.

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
| [Two unbound output ports](LeanVHDLTest/Differential/HierarchyCases.lean#L650) | An unbound instance has no elaboration effect. [§14.5.4](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=226) | Accepts two unbound instances connected to one unresolved signal. | ✓ Accept. We previously counted both outputs as sources. |
| [Explicit OPEN and missing default binding](LeanVHDLTest/Simulation/Subprograms.lean#L972) | Neither instance creates a port. [§7.3.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=116) and §14.5.4 | In both cases the instance tree contains a formal output. The caller’s bit is `'0'` at 1 ns. | ✓ Preserve the caller’s initial `'1'`. |

The two [signal probes](tests/GHDL/Subprograms.md) each use one output.
One uses `use open` with a matching entity available. The other has
no matching entity. In both runs, GHDL's `--disp-tree=port` shows
the unbound output. Removing the instantiation leaves the bit at
`'1'` in GHDL. A bound entity with an undriven output is a separate
case. That port exists after elaboration and contributes a source
under [§6.4.2.3][sources].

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

## Output conversion on an INOUT array variable

| Fixture | VHDL-2008 | GHDL 6.0.0 LLVM | LeanVHDL decision |
|---|---|---|---|
| [`formals`](LeanVHDLTest/CircuitIR/Synthesis/Processes.lean), `edit(complement(v) => complement(t))` | [`4.2.2.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=35) and [`6.5.7.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=95) apply the actual-side conversion on entry and the formal-side conversion on output. | The input conversion runs. The modified array fails to reach the caller. | ✓ Apply both conversions. All four outputs agree with GHDL when the two conversions are written explicitly. |

The only argument of `edit` is a two-bit variable. It has no aliases in
the procedure. For input `00` the formal arrives as `11`. The XOR assignment
changes it to `10`. Complementing the result gives `01` and reversing the
two lanes in `drive` gives the expected output `10`. Tracing GHDL shows
`11` at entry and `10` at exit, only one call to `complement` and `00`
in the caller. The behavior of an unaliased actual here should be the
same with copying and reference passing.

| Input | LeanVHDL | GHDL converted association | GHDL explicit conversions |
|---|---|---|---|
| `00` | `10` | `00` | `10` |
| `01` | `00` | `10` | `00` |
| `10` | `01` | `01` | `01` |
| `11` | `11` | `11` | `11` |

Run `lake exe ghdl_tests synthesis`. The [comparison](LeanVHDLTest/Differential/Synthesis.lean)
checks both original transcripts and replaces only the single call with
`t := complement(t); edit(t); t := complement(t);` in a separate GHDL
work library. A GHDL version that matches the original directly passes
without this exception. A different mismatch fails the run.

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
| `write(row, 0.1 + 0.2)` | [§5.2.5][real] describes floating-point approximations. [§16.4][textio] covers TEXTIO formatting. | Prints `3.0000000000000004e-1`. | ✓ Round both typed operands and their sum to binary64. The output agrees with GHDL. |
| Failed `READ` with GOOD in [`badInput`](LeanVHDLTest/Standard/TextIO.lean) | [§16.4][textio] leaves VALUE undefined. GOOD is false and the input line stays unchanged. | The INTEGER destination receives `integer'left`. | ✓ Copy out the default of the OUT formal. Testbenches should use VALUE only after a successful read. |

The distinction in the first row arises before formatting. Both implementations print
`3.0e-1` for the literal `0.3`. The two rounded operands in the sum produce
the next binary64 word. [§5.2.5.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=56)
requires an IEEE floating-point representation of at least 64 bits for
typed floating-point values. We use binary64 for those types. For a
[universal expression](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=157)
we retain the additional precision of rational arithmetic until conversion.
The former evaluator applied that extra precision to typed values as well.
The [new evaluator](LeanVHDL/Standard/Binary64.lean) rounds every typed
result. REAL output uses up to 17 significant digits. Tests that require a fixed number of decimal
places can supply `DIGITS` explicitly.

## Boundary audit

Run `lake exe ghdl_tests audit` to reproduce these results. The
[native regressions](LeanVHDLTest/Standard/Conformance.lean) check the
expected output without GHDL. The [comparison driver](LeanVHDLTest/Differential/Audit.lean)
also runs controls and operand sweeps. On GHDL 6.0.0 the 64 designs
produce 6,553 identical records, 28 different records, a bounds
failure before `remWide` can write its result and the `booleanPrefix`
[parser rejection](#decisions-from-reduced-cases).
Several rows can expose the same defect.

### Timers and physical literals

GHDL's [physical literal evaluator](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-evaluation.adb#L65-L77)
converts the scaled floating-point product directly to Ada `Int64`.
That conversion rounds to the nearest integer. It explains the difference
in the `literal` row below.

| Case | VHDL-2008 | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| `expiryChange` | In [§14.7.4][implicit] an event takes priority over the scheduled expiry of `stable`. Activity takes priority for `quiet`. | Both attributes become true at 4 ns despite the event. | ✓ Both stay false through 5 ns and become true at 6 ns. |
| `expiryRepeat` | A transaction that repeats the current value is activity without an event. | Both become true at 4 ns. | ✓ Only `stable` becomes true at 4 ns. `quiet` becomes true at 6 ns. |
| `literal` | [§5.2.4.1][physical] takes the floor of the unsigned coefficient times the primary-unit scale. Unary minus acts on that value. | `1.75 fs`, `-1.75 fs` and `0.0000009 ns` yield 2, −2 and 1 fs, consistent with nearest rounding. | ✓ Return 1, −1 and 0 fs. Both tools give zero for `0.25 fs`. A separate probe of `2#1.11# fs` reproduced the same 1 versus 2 fs difference. |

The two timing designs drive a bit high at 2 ns. A second transaction at
4 ns coincides with expiry of the two-nanosecond interval. Both tools see
the same `active` and `event` flags. Moving that transaction to 3 or 5 ns
makes the entire trace agree in both variants. This isolates the difference
to the simultaneous expiry and update. The tests sample every nanosecond
through 7 ns. They also show that a repeated assignment leaves `stable`
unaffected.

### TEXTIO input

[§16.4][read] uses the string representations in [§5.7][representation].
The fixtures print GOOD, the value on success and the remaining line.
For an unsuccessful read we follow the recovery example in
[§16.4][textio] and keep the original line. We do not compare the
undefined OUT value. Whitespace-only input is a recovery choice because
the text also requires skipping leading whitespace.

| Case | GHDL 6.0.0 observation and cause | LeanVHDL decision |
| --- | --- | --- |
| `integerRead` on `1_003`, `10E2`, `2#101#`, `16#FF#` | The [INTEGER reader](LeanVHDL/Standard/VHDL2008/STD/TextIO.lean#L953) stops at the first nondecimal digit, leaving a suffix. | ✓ Read the full abstract literal without a point, giving 1003, 1000, 5 and 255. |
| `integerRead` on `2E-3`, `11e+` and `-12__3` | The same decimal-only loop accepts 2, 11 and −12, leaving the rest. | ✓ Reject an integer exponent containing a minus, an incomplete exponent or successive underscores under [§15.5.2][decimal]. Keep the input on failure. |
| `integerRead` on `-001` and `-00004` | The reader stores the sign in the running value. A first digit of zero loses the sign and the results are 1 and 4. | ✓ Preserve the sign separately and return −1 and −4. |
| `integerRead` on a lone sign or two spaces | The end-of-line path accepts the sign as ±1 and clears the line even on whitespace-only failure. | ✓ Require a magnitude for INTEGER. Return false for all three and preserve the line for retry. |
| `realRead` on `1_0.3`, `1.2_3`, `2#1.1#` | The decimal reader rejects the first and third inputs and stops at the underscore in the second. | ✓ Accept abstract literals with a point. The values are 10.3, 1.23 and 1.5. |
| `bitRead` on `10_001` | The [BIT_VECTOR reader](LeanVHDL/Standard/VHDL2008/STD/TextIO.lean#L782) rejects the underscore. | ✓ Skip the separator and return `10001`. Both reject `1__0101`. |
| `timeRead` on `0.01 ns` and `0.012 ns` | The [second pass](LeanVHDL/Standard/VHDL2008/STD/TextIO.lean#L1406) skips leading zeros without decreasing the fractional place value. Results are 0.1 and 0.12 ns. | ✓ Return 10 and 12 ps. |
| `timeRead` on `10 hr` | The result wraps to −893488147419.103232 ns with GOOD true. | ✓ At 1 fs resolution the coefficient exceeds [TIME'HIGH](LeanVHDL/Standard/VHDL2008/STD/Standard.lean). Return false before conversion can overflow. |
| `timeRead` on `10_000 fs`, `fs` and `-us` | The [TIME scanner](LeanVHDL/Standard/VHDL2008/STD/TextIO.lean#L1238) expects decimal digits and a unit separator. It rejects all three. | ✓ Allow digit separators and [implicit magnitude one][physical]. Return 10 ps, 1 fs and −1 µs. |
| `timeRead` on `1 fsx` | The scanner accepts the known two-letter prefix `fs` and leaves `x`. | ✓ Check the complete unit identifier. Reject `fsx`. Both reject `1 ns1` and `2ns`. The latter lacks the [required separator][separator]. |

### An inconsistent NUMERIC_STD temporary

| Case | Package contract | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| `remWide` computes `16 rem to_unsigned(3, 4)` with variables | [A.30](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean#L335) specifies a result as wide as the right operand. | The bounds check at `numeric_std-body.vhdl:909` stops simulation. | ✓ Return `0001` using the declared operation and width. |

The [A.30 body](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean#L2611)
allocates both the dividend and `XREM` at five bits because 16 requires
five bits. The [vector remainder](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean#L2528)
returns four bits for this divisor. Assigning those four bits to `XREM`
fails before the final resize. GHDL correctly detects the length mismatch.
The defect lies in the package body. [§16.8.5.2][numeric] requires
equivalent return values for optimized implementations. Here the body
never returns, so we explicitly choose the result described by A.30.
The audit tests dividends 1 through 15 in the normal sweep and isolates
the failing operation for a wider dividend.

The [NUMERIC_BIT A.30 body](LeanVHDL/Standard/VHDL2008/IEEE/NumericBit.lean#L2371)
resizes the remainder to the temporary's length before assignment. The
BIT sweep therefore includes `j rem a` for dividends 16 and 17 and
all 15 nonzero four-bit divisors. Both simulators agree on all 30 rows.
The full two-valued extension adds 2,721 sweep records and two null
operand probes. All 2,723 matched GHDL, including the diagnostics.

### LeanVHDL defects corrected during the audit

| Regression | Cause and governing rule | Result in both tools after correction |
| --- | --- | --- |
| `boundary` | Unbounded integer division skipped the intermediate widths of [A.25 and A.26](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean#L2492). | ✓ Four-bit signed −8 divided by scalar 8 yields `0000` via A.25. Scalar −8 and −16 divided by four-bit −1 each yield `1000`. Only the latter warns on narrowing. |
| `physical` and `physical-scaling` | The evaluator lost the distinction between INTEGER and REAL scaling. The analyzer also excluded physical `mod` and `rem` and missed the integer context of a time ratio. [§9.2.7][multiply] distinguishes these overloads. | ✓ For `t = -5 fs`, `t / 3` yields −1 fs, `t / 3.0` yields −2 fs, `t mod 3 fs` yields 1 fs, `t rem 3 fs` yields −2 fs and `t / 2 fs` yields −2. |
| Numeric type conversions | Simulation accepted only array conversions. [§9.3.6][convert] requires nearest rounding to integer and permits either result at a tie. | ✓ Both choose ties away from zero, including `integer(-2.5) = -3`. |
| `ordering` | The analyzer allowed ordered array comparisons but execution lacked [§9.2.3][ordering] positional ordering. | ✓ Compare discrete elements from the left across opposite directions. A proper prefix precedes the longer value. |
| Numeric warnings | The earlier messages omitted some null-argument cases and used inconsistent spelling. The `signed-null` and `unsigned-null` designs check empty operands separately from metavalues. [§16.8.5.2][numeric] permits different message text. | ✓ Check diagnostic counts and compare the numeric message text as an additional compatibility check. |

Both implementations originally rejected some valid TEXTIO fields.
The new native expectations cover the standard-required behavior even
where the GHDL package still differs.

## Local arrays

| Case | VHDL-2008 | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| Bit matrices | §9.2.2 limits predefined array logical operators on `BIT` and `BOOLEAN` to one dimension. | Accepts the matrix declaration. | ✓ Create logical operator profiles only for eligible one-dimensional arrays. An invalid profile previously prevented analysis of the entire matrix declaration. |
| Equal storage size, different shape | §9.2.3 matches elements by position in each dimension. | Two nonempty matrices with lengths `(2, 3)` and `(3, 2)` compare unequal. Assignment fails. | ✓ Compare the dimensions before relying on the flat values. Check lengths per dimension at assignment. |
| Two null operands of `&` | [§9.2.5(a)](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=139) makes the result the right operand. | The LLVM backend crashes with two statically null ranges. The unconstrained formal control returns `2 to 1`. | ✓ Preserve the right range for both static and runtime inputs. |
| Two null matrices | §§5.3.2 and 9.2.3. A null range in any dimension makes the array null. Two null arrays of the same type compare equal. | Reports unequal for lengths `(0, 3)` and `(3, 0)`. | ✓ Follow [IEEE Std 1076-2008][lrm]. Equality returns true and inequality returns false. |
| Indexing a slice in `tc1127` | §§8.4–5. The slice determines the index range for the next selection. | Stops on index 1 into `2 to 2`. | ✓ Use the immediate prefix's range, including for a nested write. |
| Whole array assignment in `tc1416` | §10.6. Source and target have different lengths. | Stops on a 20-element source and a 10-element target. | ✓ Report the length mismatch during ordinary execution. |

The [`null-concatenation` fixture](LeanVHDLTest/Simulation/Arrays.lean)
combines `bit_vector(6 downto 7)` and `bit_vector(2 to 1)`. Both lengths
are zero. GHDL 6.0.0 accepts the semantic check with `-s`. During
[LLVM translation](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap7.adb#L2051-L2061)
the static length contributes no expression and there are no dynamic
lengths to add. The assertion at line 2060 fails because the generated
length expression is still absent. The [driver](LeanVHDLTest/Differential/Audit.lean)
recognizes only this crash on this fixture, and separately checks `-s`.
The control passes the arrays through unconstrained parameters. Both
tools must run that control and preserve the right range.

The [`nullMatrices` fixture](LeanVHDLTest/Simulation/Arrays.lean) compares
two variables of one two-dimensional array type. Their constraints are
`(3 to 2, 1 to 3)` and `(1 to 3, 5 to 2)`. The
[GHDL equality generator](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap7.adb#L5877-L5909)
returns false on the first dimension length mismatch. It reaches the
zero-element loop exit only after all lengths match. The
[comparison](LeanVHDLTest/Differential/Audit.lean) recognizes the extra
report only on GHDL 6.0.0 and requires the completion report as well.
The native suite always requires the standard result.

## Local records

The [record suite](LeanVHDLTest/Simulation/Records.lean) includes the
[composite bounds fixtures](LeanVHDLTest/Simulation/CompositeBounds.lean).
Both tools reached the expected stages for [all 46 cases](tests/GHDL/Records.md).
They completed 29 designs, rejected 11 during analysis, stopped three at
initialization and caught three bounds errors during simulation. They also
produced identical histories for all eight signals in the
[packet buffer](LeanVHDLTest/Examples/LeanFiles/Records/PacketBuffer.lean).
The [comparison runner](LeanVHDLTest/Differential/Audit.lean) uses ordinary
warning settings. Clause numbers refer to [IEEE Std 1076-2008][lrm].

| Case | VHDL-2008 and GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- |
| `rom-function`, `record-result`, `activation-word-width` | [§5.3.2.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=62) and §5.3.3. GHDL preserves the actual word range across a function call. | ✓ Bind open elements and fields recursively. A folded value previously replaced the formal parameter and reset its field range. |
| `slice-logical-result`, `concatenated-words` | [§9.2.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=133) and [§9.2.5](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=139). GHDL preserves the array range for logical results and the word range inside a concatenation. | ✓ Keep the logical operand’s range. Determine the outer concatenation range separately from the element range. |
| `matrix-field-initializer`, `matrix-field-assignment` | §§5.3.2 and 10.6. GHDL rejects a 2 × 3 field in place of a 3 × 2 field. | ✓ Compare the length of every axis before accepting the flattened contents. |
| `single-index-evaluation`, `converted-index` | §§6.5 and 10.7. GHDL evaluates the selected variable’s index once, including when both conversions are present. | ✓ Read through the captured path and reuse it for copy-back after suspension. |
| `shadow`, `function`, `record-return-array` | §8.3 uses the record type of the prefix to identify its field. GHDL accepts the same names in two record types with opposite field orders and a same-named local variable. | ✓ Bind the field by declaration ID. A function result can also be the prefix of a field selection. |
| `mixed`, `sameBase`, `choices` | §9.3.3.2 requires the fields covered by a single association to have the same type. GHDL accepts `natural` with `positive` and rejects `integer` with a distinct integer type. | ✓ Check the common base type before resolving the expression. Evaluate it for each associated field and enforce that field's subtype. |
| `constraint`, `aggregate-constraint` | §§9.3.3.2 and 10.6. GHDL reports a bounds failure for a dynamic tag outside `0 to 7` in both assignment forms. | ✓ Check individual updates and construction of the whole record during execution. |
| `copyback` | §4.2.2.2. A scalar variable output targets the component selected at entry. GHDL preserves the other field written while the procedure runs. | ✓ Capture the destination path and apply it to the caller's current value on return. |
| `attribute`, `range` | §16.2.3. The selected payload supplies the array bounds in both tools. | ✓ Resolve the full field prefix before determining its bounds. |

## Array aggregates and assignment targets

The [aggregate suite](LeanVHDLTest/Simulation/Aggregates.lean) checks 36
designs. GHDL and LeanVHDL agree on 32. Three differences involve
GHDL code generation and one involves alias analysis. The [comparison
runner](LeanVHDLTest/Differential/Audit.lean) checks the native result
first and recognizes only the recorded LLVM diagnostic for each case.
`ghdl -s --std=08` runs the analysis separately from code generation.

| Case | VHDL-2008 | GHDL 6.0.0 LLVM | LeanVHDL decision |
| --- | --- | --- | --- |
| `named-target` | §§9.3.3.3 and 10.6 allow single index choices naming distinct locally static variables. | Analysis succeeds. [Translate_Variable_Array_Aggr](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap8.adb#L971-L998) handles positional choices only. An explicit index reaches `Error_Kind` with `IIR_KIND_CHOICE_BY_EXPRESSION`. | ✓ Order by index and swap the elements. The separate positional `swap` control runs on both tools. |
| `slice-target` | §§9.3.3.3 and 10.6 allow two disjoint slice names of the aggregate type. | Analysis succeeds. The [slice translation](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap8.adb#L951-L966) calls [Slice_Base](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap3.adb#L3260-L3266). Its [element subtype lookup](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap3.adb#L1186-L1201) dereferences missing type information at line 1191. | ✓ Capture both slices before writing. Swapping the halves of `1011` yields `1110`. |
| `overlap` | §10.6 prohibits identifying one variable twice. Both slices include index 2. | Analysis succeeds incorrectly. [Is_Disjoint](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_stmts.adb#L138-L179) compares indexed names but falls through for slices. Code generation then fails at the same line 1191. | ✓ Reject during analysis. The internal failure is not counted as a rejection. |
| `alias-overlap` | §10.6 prohibits selecting the same element twice. In `alias v : bit_vector(2 to 3) is a`, `v(2)` denotes the first element of `a(1 downto 0)`. | Accepts and executes `(a(1), v(2)) := a`. Comparing the spellings or index labels misses the shared destination. | ✓ Translate each index to its position in the original array before checking overlap. The `alias-disjoint` control uses equal labels for distinct elements. |
| [Guarded transport and selection](LeanVHDLTest/Simulation/Signals.lean#L77) | [§11.6](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=189) gates the entire assignment to an ordinary target. | A transport transaction scheduled at 1 ns survives the guard falling at 2 ns. | ✓ Deliver at 4 ns. Re-evaluate the inputs when the guard rises again. |
| `mixed-guard` and Billowitch `tc1746` | §11.6 prohibits mixing guarded and unguarded signals in a concurrent target. | Rejects the mixture. | ✓ Check every destination. The initial implementation looked only for a single root and missed this case. |
| `initial-shape`, `returned-shape` | §§5.3.2 and 10.6 require matching lengths for each dimension when copying an array into a constrained object. | Reports a bounds failure during initialization or after the function returns, respectively. | ✓ Check every dimension before folding an initializer or storing a function result. The initial elaborator incorrectly accepted a 2×3 value for a 3×2 constant. |

## Force and release

The [force tests](LeanVHDLTest/Simulation/Force.lean) check 32 designs.
The [generated results](tests/GHDL/Force.md) separate parser failures
from wrong simulation results. Clause references follow
[IEEE Std 1076-2008][lrm]. The observations below apply to GHDL 6.0.0 LLVM.

| Case | VHDL-2008 | GHDL observation and cause | LeanVHDL decision |
| --- | --- | --- | --- |
| `force-delta`, `force-pulse`, `force-priority` | §§14.7.3 and 14.7.5 apply changes at signal update, checking release before force. | Both tools agree on delta timing and the priority of force over release. | ✓ Preserve the current snapshot until the next update. |
| `force-same` | §14.7.3.1 counts a force or release as activity. | Both tools toggle TRANSACTION without a value event. The initial bit is unspecified. | ✓ Test the toggle and avoid assuming its starting polarity. |
| `force-both`, `force-output`, `force-inout`, `force-release-out` | [§10.5.2.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=165) permits explicit IN and OUT on these signals. | [Parse_Force_Mode_Opt][force-parser] sets a flag but never advances past the keyword. Expression parsing sees IN or OUT. Release expects a semicolon at OUT. | ✓ Keep independent overrides for the driving and effective values. |
| `force-input-out` | §10.5.2.1 prohibits OUT on an input port. | The same parser error masks this semantic error. | ✓ Parse the mode, then reject the port and mode combination. |
| `force-conditional`, `force-selected` | §§10.5.3 and 10.5.4 allow conditional and selected expressions. | [Simple force parsing][force-parser] stops after one expression. [Selected assignment parsing](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-parse.adb#L7725-L7802) expects a waveform. | ✓ Execute only the chosen expression. A missing final alternative can leave an earlier force in place. |
| `force-driver` | [§14.7.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=229) keeps driver scheduling independent of the forced effective value. | [Mark_Force_Active](https://github.com/ghdl/ghdl/blob/v6.0.0/src/grt/grt-signals.adb#L3810-L3826) activates the net. The [one-driver path](https://github.com/ghdl/ghdl/blob/v6.0.0/src/grt/grt-signals.adb#L3725-L3754) consumes the next transaction without checking its timestamp. The 1 ns value is visible at 500 ps. | ✓ Retain the queue. At 1 ns the driver changes to one while the visible signal stays zero. |
| `force-input` | §14.7.3.3 takes the port's forced effective value before considering its actual. | [Can_Collapse_Signals](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem.adb#L286-L325) shares a directly connected input with its actual. The child force changes the parent in the VCD. | ✓ Apply the override at the child. Keep the parent at zero until its own update at 2 ns. |
| `force-member`, `force-release-member` | §10.5.2.2 prohibits targeting part of a composite governed by one resolver. | Both designs run. The [semantic check](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_stmts.adb#L1227-L1232) is marked TODO. | ✓ Reject both. The `force-whole` and element-resolved `force-slice` controls run in both tools. |
| `force-empty` | §14.7.3.2 uses the default value when a signal has no sources. | The [resolved propagation path](https://github.com/ghdl/ghdl/blob/v6.0.0/src/grt/grt-signals.adb#L3450-L3472) invokes the function with an empty array after release. Returning `10` for that input distinguishes it from the initial `00`. | ✓ Recover `00`. A bus whose drivers are all disconnected is a different case. |

[force-parser]: https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-parse.adb#L8221-L8282

The [fault example](LeanVHDLTest/Examples/LeanFiles/Scheduling/ForcedSignal.lean)
produced the same six settled VCD values across two signals. Both tools
also ran the upstream GHDL cases for issues
[1416](https://github.com/ghdl/ghdl/tree/v6.0.0/testsuite/gna/issue1416),
[2471](https://github.com/ghdl/ghdl/tree/v6.0.0/testsuite/gna/issue2471),
[2481](https://github.com/ghdl/ghdl/tree/v6.0.0/testsuite/gna/issue2481)
and [2867](https://github.com/ghdl/ghdl/tree/v6.0.0/testsuite/gna/issue2867).
The last case runs to 10 µs. It exposed a LeanVHDL bug in resolving an
unconstrained signal parameter's `'range` as an aggregate choice. The
`force-formal` control checks both ascending and descending actuals.
These four additional upstream runs are separate from the local table.

## Guarded signals and disconnection

The [27 local designs](LeanVHDLTest/Simulation/Guards.lean) check block
conditions, guarded assignments and disconnection under
[IEEE Std 1076-2008][lrm]. The [results](tests/GHDL/Guards.md) distinguish
language diagnostics from compiler and executable failures. The
[runner](LeanVHDLTest/Differential/Composite.lean) requires each Lean
outcome independently. Eighteen cases agreed at the expected stage.
Both tools rejected one more at different stages.

| Case | VHDL-2008 | GHDL 6.0.0 LLVM | LeanVHDL decision |
| --- | --- | --- | --- |
| `guard-cycle`, `guard-timer`, `guard-input` | §§11.2, 14.7.4 and 14.7.5.2 initialize the implicit guard before processes start and update it on activity of a dependency. | Agrees on initialization, repeated values, timer expiry, nested guards and input propagation. | ✓ Record activity without an event for an unchanged result. Update dependent implicit signals before resuming processes. |
| `guard-kind`, `guard-resolver`, `guard-partial` | §14.7.3.2 distinguishes an empty bus from a disconnected register. A source of a whole-composite resolver must disconnect as a unit. | The empty resolver returns `11` on the bus. The register keeps `01`. Partial disconnection fails at runtime. | ✓ Omit disconnected sources. Resolve an empty bus and retain the register's last driving value. Reject a partial source. |
| `guard-elements`, `guard-null-slice` | [§7.4](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=118) allows locally static element and slice names. | Both `-s` and `-a` raise an assertion. [Sem_Disconnection_Specification][ghdl-disconnect] reads `Named_Entity` on a node without that field. | ✓ Apply each delay to the selected scalars. Unspecified positions have zero delay. |
| `guard-mark` | §7.4 requires the same type mark as in the declaration. | Accepts `std_logic` for a signal declared with `subtype level is std_logic`. The [check][ghdl-disconnect] compares the resolved types. | ✓ Require the declared mark `level`. Preserve the mark when applying an anonymous constraint. |
| `guard-scope` | §7.4 requires a signal from the enclosing declarative part or a subelement of such a signal. | Accepts a signal from the outer architecture in a block specification. The [same-part check][ghdl-disconnect] is marked unfinished. | ✓ Reject the out-of-scope specification even though the name is visible. |
| `guard-late` | §7.4 disallows a later matching declaration after a wildcard. | The [wildcard branch][ghdl-disconnect] omits the check. The generated program aborts. | ✓ Reject the late declaration. |
| `guard-header` | §§11.2 and 12.2 put the condition before the block port's declaration. | Accepts a forward reference to that port. The generated program aborts. | ✓ Resolve the condition in its enclosing context. |
| `guard-output` | §11.2 forbids sources on the implicit guard. | Accepts a child output as its source and reports a null access during elaboration. Both tools reject the direct assignment in `guard-source`. | ✓ Reject both sources before simulation. |
| `guard-negative` | §7.4 requires a static nonnegative time. | Detects the negative time during elaboration. | ✓ Diagnose a known negative value during analysis. Check generic-dependent values at elaboration. |
| `guard-null` | §§10.5.2.2 and 11.6 distinguish a sequential null transaction from an implicit guarded disconnection. | [Translation](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap8.adb#L4276) emits `__ghdl_signal_next_assign_null` for a later waveform element. The runtime lacks the symbol and linking fails. | ✓ Drive at 1 ns, disconnect at 2 ns and reconnect at 4 ns. Both tools execute a separate first-element null in `guard-driving`. |

For the [bus and register example](LeanVHDLTest/Examples/LeanFiles/Scheduling/GuardedBus.lean),
both VCD exports agree on all seven settled records across `enable`,
`wire` and `held`. LeanVHDL also exports `bench.gate.guard`. GHDL leaves
the `gate` scope empty. This is a difference in trace visibility. The
condition itself is checked inside the simulation. The Lean JSON trace
shows the guard rising at 5 ns Δ0 and the bus reconnecting at 5 ns Δ1.

For `guard-late` and `guard-header`, `--elab-run` returned 255. Running
the generated executable directly returned 134 (SIGABRT) with no diagnostic.
The invalid forward references explain why analysis should have stopped.
The precise cause of each abort remains unconfirmed. The [crash
report](tests/GHDL/Crashes.md) distinguishes those aborts from the
reported internal null access and excludes the link failure.

[ghdl-disconnect]: https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_specs.adb#L1232-L1335

## Composite signals and ports

The [signal suite](LeanVHDLTest/Simulation/Signals.lean) contains 18
designs. Both tools produced the expected result in 17. The remaining
design uses explicit `inertial` in an input association. The GHDL
6.0.0 parser rejects that keyword before it analyzes the expression.
The runner checks that diagnostic separately. Clause numbers refer to
[IEEE Std 1076-2008][lrm].

| Case | VHDL-2008 | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| `dynamic`, `slices`, `range` | §§8.4–5 and 14.7.2. Driver discovery uses the longest static prefix. Execution selects the destination. | Preserves the address at scheduling time and stops on column 2 outside `0 to 1`. | ✓ Allocate all possible leaves under the static prefix. Check each dimension and update only the selected leaves. |
| `rebase`, `procedure-conflict` | §4.2.2.3 gives the caller drivers for the complete actual of an `out` signal parameter. | Writes the right position of a reversed actual. Rejects another source on its untouched left position. | ✓ Relabel positions for the formal and check conflicts on every actual leaf. LeanVHDL previously counted only the component assigned in the procedure body. |
| `nonstatic-port`, `expr-port` | §6.5.6.3 requires a static name for a direct signal actual. A dynamic input expression gets an implicit assignment. | Rejects `a(addr)` and accepts `a(addr) xor '0'`. | ✓ Distinguish the two forms during analysis. Preserve the constant half of the port during initialization. |
| `parts-port` | §§6.5.6.3 and 14.3.5 allow `inertial a(addr)` for an input. | Rejects `inertial` in the parser, as in the [scalar case](#analysis-and-elaboration). | ✓ Accept the expression. The output changes from `10` to `11` when the address changes. The `expr-port` control executes in both tools. |
| `resolved`, `group`, `incomplete`, `tc80` | §§4.6 and 6.4.2.3 distinguish whole-object resolution from independent element resolution. Each source of a whole resolved composite must cover every scalar subelement. | Resolves two words to `11`. Rejects the incomplete source when running the design. | ✓ Assemble one complete value per source. Reject incomplete sources during elaboration. Resolve nested `std_logic` elements separately when there is no enclosing resolver. |

GHDL writes `is not handled` comments for the records and arrays of
records in the [lane selector](LeanVHDLTest/Examples/LeanFiles/LaneSelector/Bench.lean).
This limits the VCD export. The [comparison harness](LeanVHDLTest/Differential/Timed.lean)
adds twelve scalar or vector probes to the GHDL copy. All twelve field
histories and both address histories agree after settling each physical
time. These probes cannot establish delta-by-delta agreement.

## Generic instances and package bodies

The [generic](LeanVHDLTest/Simulation/Generics.lean) and
[subprogram](LeanVHDLTest/Simulation/Subprograms.lean) tests supply the
same source to both tools. The [comparison runner](LeanVHDLTest/Differential/Audit.lean)
checks the GHDL version, fixture and diagnostic. For LLVM translation
failures it also requires semantic analysis with `ghdl -s --std=08` to
succeed. These failures provide no reference value. If compilation
succeeds, the usual checks apply.

| Case | VHDL-2008 | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| [`namedRange`](tests/GHDL/GenericTypes.md) | [§6.5.7.2][generic-map] permits a subtype indication as the actual of a type generic. Naming the formal leaves this rule unchanged. | The [parser](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-parse.adb#L9445-L9475) handles `range` on the positional path but reads only an expression after `=>`. It accepts both the positional range and a previously declared subtype. | ✓ Both maps of `integer range 2 to 7` give an initial value of 2 and a high bound of 7. |
| [`fieldConstraint`](tests/GHDL/GenericTypes.md) | [§6.5.7.2][generic-map] also allows a record subtype indication. | [Association analysis](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_assocs.adb#L46-L84) converts the parenthesized actual to an array subtype before checking the type mark. A local record subtype succeeds. | ✓ Resolve the type first. In both forms `data` has range `5 downto 3` and bit 3 is zero. |
| [`literalAsType`, `typeAsValue`](tests/GHDL/GenericTypes.md) | [§6.5.7.2][generic-map] distinguishes formal types and constants. | Both `-a` and `-s` crash. [Subtype analysis](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_types.adb#L2453-L2476) reads `Subtype_Type_Mark` on a literal. For the reverse error `sem_expression_ov` receives a subtype definition. | ✓ Reject both with a source diagnostic during analysis. |
| [`issue412 source`](tests/GHDL/RTL.md) | [§6.5.7.2][generic-map] allows [the FIFO wrapper](https://github.com/ghdl/ghdl/blob/v6.0.0/testsuite/synth/issue412/my_fifo.vhdl) to pass `std_logic_vector(7 downto 0)` to `T`. | Semantic analysis succeeds. LLVM translation crashes at the same line 2312 as `genericentity`. GHDL’s separately synthesized VHDL runs the bench successfully. | ✓ Preserve the index constraint on every word. The [bench](LeanVHDLTest/Differential/Upstream/RTL/Benches.lean) checks 50 reads across stalls, pointer wraps and concurrent writes. |
| `genericentity`, `seeded` | [§6.5.3][generic-types] lets an interface type denote the actual subtype. The actual `bit` determines the port types in `genericentity` and the type of the constant `seed` in `seeded`. | [Entity elaboration translation](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap9.adb#L2297-L2314) dereferences missing entity information when it requests `Block_Decls_Ptr_Type` at line 2312. | ✓ Bind the type before checking dependent declarations. The output settles to `'1'` and the second bench reads its seed and width. |
| `nested` | [§§4.8–4.9][package-bodies] permit a local package body and instantiation. The function can read the instance constant. | [Call argument translation](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap8.adb#L3453-L3468) fails an access check while inspecting `Formal_Info.Interface_Decl` at line 3461. | ✓ The local `plus_two.offset(7)` returns 9. The `pkg` control with a library-level template runs on both tools. |
| `constrained`, `badmap`, `funcmap`, `wrongfuncmap` | [§6.5.5][generic-packages] requires the supplied package to have matching actual generics for an explicit map. | [Sem_Association_Package](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_assocs.adb#L1640-L1655) handles the box and raises `Internal_Error` for the other branch. All four reach line 1651. | ✓ Accept the instance with 41 when 41 is required. Reject it when 42 is required. Under [§6.5.7.2][generic-map], `twice(21)` matches 42 by value and `twice(20)` fails at elaboration. Both tools execute the boxed control `pkgformal`. |
| `defaultmap` | [§6.5.5][generic-packages] explicitly permits `generic map (default)` when all formals have suitable defaults. | The [interface parser](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-parse.adb#L2426-L2439) treats everything except the box as an association list and rejects `default` as a primary. | ✓ Check the supplied 41 against the template default and compute 42. |
| `deferred` | [§4.8][package-bodies] permits the full constant declaration in the matching nested package body. | [Get_Deferred_Constant](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_decls.adb#L1093-L1099) tests the enclosing library unit. It sees an architecture and rejects the full declaration. | ✓ Resolve the private helper in the local package body. Both tools reject a nonconforming subtype and premature use in an initializer. |
| `pick`, `mark` | [§4.4][generic-signature] uses the original template profile for the signature. A selected type mark may name an interface type. | [Sem_Uninstantiated_Subprogram_Name](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem.adb#L2415-L2425) raises an internal error for signatures, including during `-s`. | ✓ Select the integer overload before mapping 3. The result is 7. The signature with `ident.t` selects the identity function and returns 4. |
| `component`, `binding` | [§6.5.7.2][generic-map] and [§7.3][lrm] allow type generics on a component bound to an entity. | [Component translation](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap9.adb#L1265-L1276) fails an access check while looking up the component scope at line 1273. | ✓ Forward the type to the entity. With default binding and with a configuration specification, the output settles to `'1'`. |
| `mappedfunc` | [§4.2.1][generic-header] allows a generic map after the generic list in a subprogram header. | The [parser](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-parse.adb#L9180-L9191) proceeds directly to the parameter list or result type and expects `return` at the second `generic`. | ✓ Bind `t` to `integer` in the header. The call `ident(4)` returns 4. |
| `mappedblock`, `compmap` | [§6.5.7.2][generic-map] associates the interface type before ports that depend on it. | The [port association check](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem_assocs.adb#L2137-L2153) finds no associated type and reports that the expression precedes its type, even though the generic map precedes the port map. | ✓ Use the specialized interface for the block and the explicit component binding. Both forward `'1'`. |

In `pick` GHDL also reports a duplicate body before it encounters the
signature. [Find_Subprogram_Specification](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-sem.adb#L1797-L1809)
checks the profile when both declarations lack generics. When both have
generics it returns the first matching name without comparing parameter
and result types. That pairs the `bit` body with the completed `integer`
declaration. The `mark` case has only one generic function and reaches
the same signature failure without the duplicate-body diagnostic.

Of the [40 subprogram fixtures](tests/GHDL/Subprograms.md), 16 passed their assertions and reached
the final report on both tools. Both tools rejected 12 invalid designs.
Of the other 12 designs, GHDL crashed on seven, rejected three and drove
an unbound output to zero in two. The native suite checks all 40, including
the mismatched value in `wrongfuncmap`.

The [transition example](LeanVHDLTest/Examples/LeanFiles/GenericOperator/Transition.lean)
also reaches the line 2312 failure in GHDL when a wrapper supplies the
top-level generics. This happens for both `bit` and `integer`. GHDL runs
with the actual types and values substituted directly into two control
architectures. Their VCD histories match the generic LeanVHDL runs.
At 2 ns the bit changes from `'0'` to `'1'` and the integer changes
from 3 to 5. This checks the timing and values only.

The tests also exposed two LeanVHDL regressions. In `mixedOperands`, restoring
an unchanged caller frame after a function call discarded text just
appended to a TEXTIO line. Both tools now write `02XX`. In `tc1040` and
`tc1072`, the first parentheses in a chain could denote either a call
or an index. Checking the entire chain preserves the interpretation that
returns an array for the next selection. The `chained` control checks both
`make(2)(1)` and `make(2)` with an integer destination.

## Files, access values and protected objects

The [storage comparisons](tests/GHDL/Storage.md) run each design in a fresh
work directory. The scoreboard reads `4`, `-1` and `5` and writes the same
running totals to a named file and the standard output stream.

| Case | VHDL-2008 | GHDL 6.0.0 LLVM | LeanVHDL decision |
| --- | --- | --- | --- |
| `access-constraint` | [§5.4.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=67) allows null and requires a non-null designated value to satisfy the subtype constraint. | Completes the assignment of a three-bit allocation to a reference constrained to two bits. | ✓ Accept the null initializer and reject the assignment at execution. |
| `file-array` | [§5.5.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=71) distinguishes the stored length from the number of elements that fit. | Reads `abc`, reaches EOF and returns 3 for a record containing `abcdef`. | ✓ Store `abc`, consume the record and return 6. |
| `protected-wait` | [§10.2][wait] prohibits a wait inside a method declared in a protected type body. | Accepts the declaration and completes the design when the method is never invoked. | ✓ Check the body during analysis, independent of call reachability. |

The VESTs reader `tc3202` exposed a LeanVHDL error in `READ`. It sized
the field from a 60-bit variable even when the caller supplied a shorter
slice. The simulator now captures the target and uses the selected length
at each call. The [slice control](LeanVHDLTest/Standard/TextIO.lean) checks
successful reads, the unread suffix and the surrounding elements on failure.
After a bad digit, GHDL retained the old bits and LeanVHDL initialized
the slice. [§16.4][textio] leaves that output undefined when `GOOD` is false.

The GHDL [array reader](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/translate/trans-chap7.adb#L6826-L6839)
returns the smaller of the recorded and destination lengths. The companion
`file-short` test reads a two-character record into four characters and
checks the preserved suffix. Both tools agree in that direction.

## Upstream test suites

The [reproduction guide](LeanVHDLTest/Differential/Upstream/README.md)
identifies both input revisions and the commands. These results separate
syntax, acceptance at analysis, and evidence that a simulation reached its
expected report. A historical test label alone cannot settle a VHDL-2008
question.

### Decisions from reduced cases

| Case | Evidence | LeanVHDL decision |
| --- | --- | --- |
| Billowitch `tc1238`, `tc1264`, `tc1454`, `tc1525`, `tc1528` | These are negative VHDL-93 tests. Under [§9.2.9](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=144), the condition operator converts `BIT` if a direct Boolean interpretation is unavailable. GHDL accepts them in 2008 mode. | ✓ Accept the conditions. Keep rejecting implicit `BIT` to `BOOLEAN` assignment. |
| Billowitch `tc2933`, `tc2941`–`tc2944` | [§4.10](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=48) distinguishes lexical conformance from matching parameter profiles. GHDL rejects regrouped formals and adding explicit `in` in the body in both strict 93 and 08 modes. | ✓ Compare the formal groups and explicit keywords as well as the resolved profile. Ignore comments, whitespace and basic identifier case. |
| Billowitch `tc1735` | GHDL rejects `boolean'left` in a concurrent assertion but accepts the sequential form. [§11.5](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=187) gives the concurrent assertion an equivalent process and resolves ambiguity in favor of VHDL. | ✓ Accept the ordinary subtype attribute. The Lean simulation reaches the test's success report. |
| Billowitch `tc2463` and IEEE `numeric_std_tb2` A.1 and A.2 | A positional element followed by `others` sets the leftmost element before filling the rest under §9.3.3.3. LeanVHDL formerly discarded the prefix and changed the sign of a 200-bit operand. GHDL preserved it. | ✓ Fixed aggregate evaluation and constant indexing. The [native check](LeanVHDLTest/Upstream/Semantics.lean) exercises ascending and descending bounds, negation and absolute value. |
| IEEE `numeric_std_tb4` A.5–A.8 and A.11–A.14 | The mixed overloads in the [embedded package](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean#L2171) convert the integer to the width of the vector first. LeanVHDL used to skip the truncation warning if a metavalue made the result unknown. | ✓ Report the conversion warning even for an `XX` result, as GHDL does. |
| IEEE direct `f(x)'length` assertions | [§16.2.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=258) requires an array object, an alias of one or a constrained array subtype. GHDL diagnoses the bad prefix. LeanVHDL reports no compatible overload on the enclosing call. | ✓ Keep the direct form out of VHDL-2008 execution. The legal version reads the length of an unconstrained formal from each actual value. LeanVHDL previously required static bounds. |
| Billowitch `tc787`, `tc818`, `tc1664`, `tc2923`, `tc2926` | GHDL rejects non-shared variables outside their allowed regions and local signals and components in subprograms. See §§3.2, 3.3, 4.3, 6.4 and 11.2. | ✓ Check the declaration's lexical region. Signal formals are separate interface declarations. |

For `tc1735`, GHDL's [concurrent parser](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-parse.adb#L11036-L11043)
takes the PSL path in 2008 mode. That [path enables PSL scanning](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-parse.adb#L10849-L10856),
where the [scanner](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-scanner.adb#L1197-L1198)
turns `boolean` into a PSL token. The failure occurs before type resolution.
The [GNA inventory](tests/GHDL/Syntax-gna.md) shows the same failure
on `boolean'value("FALSE")` at line 66 of `bug7751/7751_tests.vhd`.
GHDL 6.0.0 lists both units with `-f --std=93c` and rejects the prefix
with `-f --std=08`. LeanVHDL accepts the VHDL attribute in both
concurrent assertion fixtures.

### Source inventory

| GHDL 6.0.0 testsuite, 9,668 VHDL files | Files |
| --- | ---: |
| Both parsers accepted | 8,514 |
| Both rejected | 838 |
| GHDL alone accepted | 113 |
| LeanVHDL alone accepted | 96 |
| GHDL failed internally | 107 |

The GHDL-only group fell from 523 to 113 after frontend changes. Examples
include external names, protected types, aggregate targets and generic
interfaces. Parsing generic subprogram headers and instantiations added
ten agreements across `issue2693`, `issue3020`, `issue3090`, `issue3110`
and `issue3138`. Inline package maps added six more across `bug057`,
`bug058` and `bug059`. Disconnection specifications added eleven
agreements across the Billowitch and Ashenden examples. Both parsers
reject the specification in the process of `tc1695`. Both parsers now accept
the optional END FOR in `issue2277/ent.vhdl` and the configuration attributes
in `tc996`. Both reject the missing separator in `tc2696`.

The [follow-up analysis](tests/ConformanceAudit.md#reviewing-the-file-listings)
found six more files that both parsers now reject. In `gna/bug014/bug3.vhdl`
and VESTs `tc2963`, a subprogram body appears in a package declaration.
In `gna/issue1646/test.vhdl` the file element has an inline constraint.
The files `gna/bug16144/adder.vhdl`, `gna/issue309/tb.vhdl` and
`gna/issue376/repro_pkg.vhdl` have no design unit. The
[grammar regressions](LeanVHDLTest/Frontend/Parser.lean) cover all three rules.

The inventory compares the Lean parser with `ghdl -f --std=08`.
Of the 113 files accepted only by that command, 97 contain PSL.
GHDL analysis rejects 14 of the other 16. In `tc2854` and `tc2861`
it still accepts colons around the digits of a based literal.
LeanVHDL requires number signs under [§15.5.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=244).

The [generated crash report](tests/GHDL/Crashes.md) lists individual
failures from the file inventory, the local driver and VESTs. It keeps
the outcome of each LeanVHDL run alongside the GHDL failure.

Of the 107 listing failures, 105 reach the null-node assertion in
[Get_Identifier](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-nodes.adb#L3842).
One reproducer is `gna/bug090/crash2.vhdl`. The other two,
`gna/issue2110/conf1.vhdl` and `gna/issue2116/name01.vhdl`, reach
`get_entity_identifier_of_architecture` with a string literal and an
attribute name respectively. In the separate VESTs analysis run, `tc45`
hits `eval_scalar_compare` on an array type after ambiguity diagnostics.
These are GHDL internal failures. None provides a language verdict or an
exception to the native test expectations.

### Billowitch VESTs

The following table records the historical run before checkpoint 20.
See [statistics](tests/Statistics.md) and [individual compliant cases](tests/VESTs/compliant.md)
for the latest published run.

We replayed all 3,096 enabled entries under VHDL-2008 rules. The
Billowitch manifests were written for VHDL-93. After the [analysis
fixes](#the-46-analysis-disagreements), 693 independent compliant cases
produced identical success reports. The [local array implementation](#local-arrays)
added 164 more, [local records](#local-records) added 74 and
[aggregates and array bounds](#array-aggregates-and-assignment-targets)
added 46. [Composite signals and ports](#composite-signals-and-ports)
added 92 more. Every earlier matching report was preserved. A success
report confirms that the test reached its checkpoint. It cannot
establish waveform equivalence.

| Group | Entries | Observation |
| --- | ---: | --- |
| Compliant, independent | 1,427 | 1,304 identical success reports. LeanVHDL alone reached the success report for `tc1735`. It rejected `tc45` before simulation. |
| File producers and consumers | 182 | Both tools accepted 177 and rejected five ambiguous aggregates. The paired execution results are below. |
| Expected analysis error | 1,472 | 1,380 rejected by both, 59 unsupported in LeanVHDL and rejected by GHDL, 33 accepted by both under VHDL-2008. No case accepted only by LeanVHDL. |
| Expected simulation error | 15 | Both tools stopped in all cases. LeanVHDL stopped at elaboration in two and during simulation in 13. |

The array and logic fixes added five shared reports in `tc2078`, `tc2079`,
`tc2095`, `tc2124` and `tc2745`. Skipping elaboration of unbound
components added 16 more. A guarded transport assignment to an ordinary
output added `tc1744`.

The [guarded signal pass](#guarded-signals-and-disconnection) added 24
matching reports. Seventeen use block conditions, guarded targets or
disconnection specifications. They include the `bus` port in `tc792`
and `tc3153` through `tc3159`. Seven more (`tc166`, `tc168`, `tc172`,
`tc173`, `tc1658`, `tc1983` and `tc1986`) use an explicit alias with
the same scalar subtype as the original object. Such an alias can share
the object's identity. In the analysis-error group, `tc1854` through
`tc1856` now fail while resolving the condition. A label cannot supply the
Boolean value of a block condition. These conclusions use VHDL-2008 rules
even though the source directory names the 1993 revision.

Of the 94 cases that reached the success report only in GHDL, 56
stopped at an explicit unsupported diagnostic in LeanVHDL. Both tools stopped before execution in 16 cases. Eleven
designs ran without the expected success note in either simulator.

The object storage changes added 31 shared success reports. These include
`tc524` through `tc528`, `tc531`, `tc541` and `tc542` with general access types
and implicit `DEALLOCATE`. In `tc536` both simulators now stop at line 47
when the process indexes position 12 in a range of 1 through 10.

The [paired file runs](tests/VESTs/file-execution.md) add a second observation
for the same 182 file entries. Both tools reached 177 matching success
reports. Three writers failed analysis. Two readers had no input. The
[individual analysis](tests/VESTs/file-io.md) also checks those reader bodies.

| Historical cases | VHDL-2008 | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| `tc708`, `tc709`, `tc712`, `tc713w`, `tc713` | [§9.3.3.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=147) permits an array-valued positional association. The concatenation can produce either a string element or an array of strings. | Rejects the ambiguous operator. | ✓ Reject both interpretations together. The original implementation chose the element first. The [qualified control](LeanVHDLTest/Simulation/Aggregates.lean) explicitly selects STRING. |

The first generic and subprogram pass retained all 1,069 previous
matching reports and added 114 matches.

| Previous stopping point | Additional matching reports |
| --- | ---: |
| Formal conversion functions on ports, including `scalar_complex(F1) => S1` in `tc406` | 94 |
| Deferred constants completed by package bodies | 7 |
| Recursive calls | 6 |
| Individual parameter associations in `tc133`, `tc134`, `tc137` and `tc158` | 4 |
| Resolving calls and selections on function results | 3 |

The [operator example](LeanVHDLTest/Examples/LeanFiles/GenericOperator/Bench.lean)
also produced matching VCD histories for `count`, `total`, `enable` and
`inverted`. Comparing the timestamps and values after decoding the VCD
identifiers and integer widths gave twelve identical entries, including
the four initial values.

The next pass added 29 matches. In `tc2990`, lookup previously found the
package signal declaration but could not find a runtime object. Each
library package instance now owns one shared signal. Two local package
instances still have distinct storage.

| Previous stopping point | Additional matching reports |
| --- | ---: |
| Shared package signals, including `tc849`, `tc857` and `tc2990` | 20 |
| Nested and multidimensional individual associations in `tc135` and `tc136` | 2 |
| Converted output parameters in `tc146` and `tc154` | 2 |
| Omitted input variables with defaults in `tc1424` and `tc1425` under [§6.5.7.1][association] | 2 |
| An overloaded range with only one common type in `tc91` and `tc1551` | 2 |
| `STANDARD.NOW` in a process variable initializer in `tc81` | 1 |

The constrained alias implementation added 15 matching reports.
Four tests give an alias an explicit subtype. Eleven select parts
of an object, including the two slices concatenated in `tc2090`.
Both tools now reject `tc170`, `tc174`, `tc175` and `tc3058` during
analysis. LeanVHDL had previously stopped at an unsupported alias.
The later [alias checks](#bit-strings-matching-statements-and-object-names) diagnose the scalar bound mismatch in `tc489`.

In the array pass, LeanVHDL reached 165 additional success reports including `tc45`. Of
those, 81 previously stopped at the restriction on array expression
types, seven at array targets, 75 at a mismatch between universal and
nominal integer literal bounds, and two at invalid implicit operators
for matrices. The later ambiguity check corrected the earlier acceptance
of `tc45`. The concatenation `C1 & C2` at line 53 has both the element
and sequence interpretations under [§9.3.3.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=147).
LeanVHDL now rejects it. GHDL reports ambiguity and then crashes in
`eval_scalar_compare`. The crash remains a separate tool failure.

In the record pass, 68 new matches came from record values, field
expressions and writable subelements. Five more (`tc1033`–`tc1035`,
`tc1040` and `tc1117`) index or slice a constrained array returned by a
function. The process compiler used to treat these values as signals.
The remaining match, `tc1157`, reads `'low` on an array field.

The aggregate pass added 20 matching reports from multidimensional
construction, 12 from target distribution and three from dynamic slices.
Four previously stopped while determining named choices or bounds.
Four needed values or ranges available only inside the call frame.
Two (`tc756` and `tc757`) need top-level generics to inherit the bounds of
their defaults. The related `tc755` needed composite signal
support and now matches. The last new match (`tc2008`) compares
two null access values. Looking up the current local operand suffices
for this case. It does not exercise allocation or deallocation.

The signal pass recovered all 64 cases that had stopped at the
scalar and vector signal restriction. A further 28 use discrete
subtype attributes. For example, `tc114` and `tc118` apply
`character'succ` to a port element. The process now reads the argument
from the current snapshot before evaluating the attribute.

One of the eleven runs without a success marker is
[`tc217`](https://github.com/ghdl/ghdl/blob/v6.0.0/testsuite/vests/vhdl-93/billowitch/compliant/tc217.vhd).
The two assertions disagree about `character'pos(character'right)`.
The success condition expects 127 and the error check expects 255.
Both tools use 255 and produce neither report. This case is excluded
from the identical success count.

The other ten manifest entries use the last entity as the top.
That leaves a test component unbound. For example, in
[`tc837`](https://github.com/ghdl/ghdl/blob/v6.0.0/testsuite/vests/vhdl-93/billowitch/compliant/tc837.vhd)
the configuration binds `LS : FOUR` inside `DBLK`. Choosing the entity
alone skips the process that checks `S1`. Selecting the outer configuration
in each file produced ten identical success messages in the two tools.
The [configuration probes](tests/VESTs/configurations.md) use the
same VHDL-2008 settings and are separate from the manifest counts.

[Chained attributes](tests/VESTs/compliant.md) now reach the success
report in `tc3162` on both simulators. Both reject `tc1172` and `tc3161`.
LeanVHDL reports an overload error for both. GHDL identifies the invalid
type mark in the first case and the lack of an equality operator for the
two enumeration types in the second.

Eleven negative cases moved from unsupported to rejection during the
generic and subprogram work. For `tc3007`–`tc3009` the full constant's
subtype does not lexically conform. In `tc3011` and `tc3012` an initializer
uses a deferred constant too early. The `premature` bench preserves the
second case. In `tc49` a constant lacks a required initializer. In `tc160`
two associations specify the same field.

The other four rejections need a qualification. For `tc61` and `tc62`
LeanVHDL diagnoses a missing initializer before GHDL's file or access
type error. For `tc144` and `tc145` the rejected procedure calls use
conversions on output parameters. LeanVHDL looks up the conversion
name as a formal and stops before checking the conversion. The legal
controls `tc146` and `tc154` still fail. Agreement on rejection alone
does not establish coverage of this rule.

The aggregate pass moved 25 negative cases from unsupported to
rejected. For example, `tc2450`, `tc2451` and `tc2470` first construct
a valid one-by-one matrix using explicitly named rows. LeanVHDL now
accepts those rows and rejects the later call. Its argument contains
`others` without a constrained context (§9.3.3.3). GHDL points at
`others` directly. LeanVHDL reports that no overload accepts the argument.

#### The 46 analysis disagreements

We compared the same 46 sources twice. With ordinary settings both
tools rejected 41 during analysis. With `--strict-bounds` in LeanVHDL
and `-Werror=runtime-error` in GHDL both rejected all 46. The
[reduced regressions](LeanVHDLTest/Upstream/Analysis.lean) include legal
controls for the new checks. Clause numbers refer to [IEEE Std 1076-2008][lrm].

| Billowitch case numbers | Cause and GHDL behavior | LeanVHDL decision |
| --- | --- | --- |
| 184–186, 3088, 3094–3098, 3103–3108 | §§6.7 and 7.2. The index used to skip specifications. GHDL checks the declared type, declaration order, class, immediate scope, coverage and value. | ✓ Resolve the attribute at the specification, check its value and track each target by declaration ID. Aliases refer to the same target. |
| 793, 797 | §§3.2 and 11.3. GHDL rejects a driving process or a concurrent signal assignment in an entity. | ✓ Require passive entity statements. Inspect nested statements and called procedures even on dead paths. |
| 1136, 1141–1144 | §8.5. GHDL rejects the wrong slice direction. | ✓ Check the prefix direction even for a null slice. |
| 1202–1203, 1712, 2919 | §§4.2.2.3, 10.2 and 11.3. A variable index prevents static identification of a signal. | ✓ Require static names in sensitivity lists and for signal parameters. |
| 1481–1482, 2059 | §10.9. Explicit choices exceed the selector subtype, or the selector is an array of Boolean values. | ✓ Check the choice domain even with `others`. The array form needs a one-dimensional array of characters. |
| 2405, 2447 | §§9.3.3.2–3. One record choice combines `others` with a field. An array aggregate combines a null range with another choice. | ✓ Require `others` alone in the final record association and a null range as the array aggregate's sole choice. |
| 2571 | §§5.2.3.1 and 9.5. GHDL rejects `2E26`. LeanVHDL had folded the equality using unbounded integers. | ✓ Check universal operands and results against the implementation range before folding the comparison. |
| 2931, 2934–2938, 2940 | §§4.3 and 4.10. A subprogram is missing its body or a same-named body belongs to a different region. | ✓ Require a matching completion. A package specification can still be analyzed separately. |
| 3028, 3031 | §13.5. A package or entity appears after a dependent unit in the same design file. | ✓ Check source positions even though the batch index visits dependencies first. |
| 1068, 1124, 1127, 1416, 2362 | §§8.4–5, 9.2 and 10.6. GHDL warns about out-of-range indices or slice bounds, a length mismatch or a negative integer exponent. | ✓ Promote provable failures under the strict option. Keep execution-dependent checks in ordinary runs. |

In `tc3104` the specification names a different entity and supplies a
real value for an integer attribute. The two tools report different
first errors. Separate controls exercise each cause. For `tc2571`, the
signed 64-bit range is an implementation choice shared by our
[embedded STANDARD](LeanVHDL/Standard/VHDL2008/STD/Standard.lean#L30)
and the [GHDL literal scanner](https://github.com/ghdl/ghdl/blob/v6.0.0/src/vhdl/vhdl-scanner-scan_literal.adb#L295-L306).

The five warning cases all stopped at a bounds check when run in GHDL
without promotion. LeanVHDL diagnosed `tc1068` and `tc1124` during
execution and `tc2362` at elaboration. With [local array support](#local-arrays),
`tc1127` and `tc1416` now reach the same failing statements during
simulation as GHDL. Previously both stopped at an unsupported expression. The [CLI test](LeanVHDLTest/Simulation/CommandLine.lean)
keeps an unreachable bad index legal under the default policy.

#### Historical negatives accepted under VHDL-2008

We repeated all 33 GHDL acceptances with `ghdl -s` on the same compiler.
Every case failed under both `--std=93` and `--std=93c` and passed under
`--std=08`. The [GHDL modes](https://ghdl.github.io/ghdl/using/ImplementationOfVHDL.html#vhdl-standards)
differ because `93c` enables relaxed rules. For example,
[`tc101`](https://github.com/ghdl/ghdl/blob/v6.0.0/testsuite/vests/vhdl-93/billowitch/non_compliant/analyzer_failure/tc101.vhd)
reads `S'STABLE(T)` on an `out` port. The other direction matters too.
In a separate architecture declaring `shared variable count : integer := 0;`,
GHDL accepted the declaration under `--std=93` and rejected it under
`--std=08`, as required by [§6.4.2.4](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=84).
This example is outside the manifest counts.

The table records analysis only. In particular, accepting a
generic package does not show that the simulator can instantiate it.

| Billowitch case numbers | [VHDL-2008][lrm] rule | LeanVHDL decision |
| --- | --- | --- |
| 101–109, 112, 1191, 1204, 1715 | §§6.5.2, 10.2 and 11.3. An `out` port can be read, used as an attribute prefix and included in a sensitivity list. The name in `tc1204` is a simple port name. | ✓ Accept all 13. |
| 394, 396 | §5.3 permits an unconstrained array as an element of a record or another array. | ✓ Accept both type declarations. |
| 766, 769, 771, 773, 775 | §6.5.6.3 allows the tested connections between `in`, `out`, `inout` and `buffer` ports. | ✓ Accept the five mode associations. |
| 789, 2927, 2993 | §§3.2, 4.3 and 4.7 allow package declarations inside an entity, subprogram or package. | ✓ Both tools now accept these three nested declarations. |
| 957 | §§4.2.2 and 6.5.2 permit reading an `out` variable parameter. Dereferencing a null access value would be a separate execution error. | ✓ Accept the declaration and body. |
| 1238, 1264, 1454, 1525, 1528 | §9.2.9 supplies a condition operator for `BIT`. | ✓ Accept the five conditions. |
| 1701 | §10.5.3 allows a conditional signal assignment inside a process. | ✓ Accept the sequential statement. |
| 2549 | §9.3.6 defines closely related arrays by dimensionality and related element types. The index types can differ. | ✓ Accept the conversion from integer to bit indices. |
| 2971 | §4.5.2 permits unary and binary overloads of `and`. | ✓ Accept the one-parameter declaration. |
| 2991 | §4.7 permits a generic clause on a package declaration. | ✓ Accept the package header. |

### IEEE-SA package tests

Both parsers accepted all 39 files in the [IEEE-SA snapshot](https://github.com/ieee-sa/IEEE-1076-Packages/tree/586ebeb9c3fcefd1ac9a07ce749d0e01e678503e/testbench).
These are 2019 working group tests. The
[selection table](LeanVHDLTest/Differential/Upstream/README.md#which-ieee-tests-run)
accounts for all 36 benches and the three supporting package files.
The [coverage report](tests/IEEE/exploratory.md) includes designs
that stop before simulation and distinguishes the separate file-free probe.

| Experiment | Configurations | Both completed | Same expected warning stopped both | Blocked before execution |
| --- | ---: | ---: | ---: | ---: |
| `NUMERIC_STD` original statements | 271 | 111 | 60 | 100 |
| `NUMERIC_STD` separate length probe | 100 | 61 | 39 | 0 |
| `NUMERIC_BIT` original statements | 187 | 77 | 26 | 84 |
| `NUMERIC_BIT` separate length probe | 84 | 53 | 31 | 0 |

All 184 blocked configurations contain the direct length prefix above.
The length probes repeat only those cases, using a typed formal. Both
tools reject the original statements during analysis. LeanVHDL reports
no compatible overload. GHDL identifies the invalid array attribute prefix.
The adapted cases exercise arithmetic that the original statements cannot reach.

The [unsigned vector benches](LeanVHDLTest/Differential/Upstream/Unsigned.lean)
use the typed formal throughout. The original workers run in source
order under a local selector. Each row matched in physical time,
statement kind, severity, text and order. The note count includes a
marker per case and a final completion marker.

| Bench | Cases | Notes | Warnings | Errors |
| --- | ---: | ---: | ---: | ---: |
| `test_nbuns` | 18 | 19 | 13 | 0 |
| `test_nuns` | 43 | 44 | 29 | 4 |
| `test_nuns_su` | 43 | 44 | 29 | 4 |

Two of the [string benches](tests/IEEE/exploratory.md) read signed
vectors whose width is shorter than the input digit groups. The
[NUMERIC_STD](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean#L5761)
and [NUMERIC_BIT](LeanVHDL/Standard/VHDL2008/IEEE/NumericBit.lean#L4607)
bodies consume the digits and check that all discarded bits match the
retained sign. LeanVHDL used to report a general read failure. It now
follows the package's truncation assertion for both hex and octal.
The overload with `GOOD` sets it to false and leaves the suffix available.

In `test_bminmax` an initial dispatcher inserted a nanosecond between
groups. The original process checks the first rising edge at exactly
2 ns, so this delayed its start past the edge. The selector now advances
by a delta cycle for that bench. Both tools receive the same clock and
the original absolute-time assertions.

The [coverage driver](tests/IEEE/exploratory.md) also compares the
original logic, string, reduction and extrema workers. Four benches
previously stopped at overload resolution. They now complete.

| Bench | Groups | Messages matched | LeanVHDL decision |
| --- | ---: | ---: | --- |
| `test_shift` | 1 | 2 | ✓ [§9.2.4](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=138) preserves the left operand’s index range. Negative distances reverse the direction. |
| `test_breduce_pack` | 6 | 7 | ✓ [§9.2.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=134) defines unary logical operators on BIT and BOOLEAN arrays. Each returns one element, including the identity for a null input and its complement for the negated operators. |
| `test_logical` | 15 | 20 | ✓ [§9.2.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=137) requires equal lengths for array matching. Both tools report four deliberate errors and continue. LeanVHDL follows GHDL's recovery values of zero for `?=` and one for `?/=`. |
| `test_new1164` | 10 | 11 | ✓ Resolve BOOLEAN `to_string` in the assertion report. Compare logic vectors lexicographically for the implicit minimum and maximum functions. |

The [native checks](LeanVHDLTest/Standard/Logic.lean) also cover a dash
in a matching ordering comparison. It raises a severity ERROR assertion.
For equality a dash matches any level, including U. The comparison of
two logic vectors combines the positional results with AND. A known
mismatch forces zero even when a different pair gives X or U.

The [fixed-point adapter](LeanVHDLTest/Differential/Upstream/Unsigned.lean)
ran all three groups of `test_fixed_nr`, including the original wrapping
and truncating package instance. Both tools produced the three case
markers and the completion note. The adapter retains the math import and
replaces the VUnit dispatcher.

We also tried `test_fixed`, `test_fixed2` and `test_fixed3` with a local
dispatcher. GHDL reached completion for the runs with 167, 95 and 68
active cases respectively. All three now resolve the math imports.
The first two use `'range` to slice operands before conversion.
The analyzer now resolves those selections as slices.

The first run past those selections uncovered two additional differences.

* In group 35 of `test_fixed`, the signed target was one bit too short.
  The [width queries](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L4458)
  count the sign separately. For a signed word with seven bits and three
  fractional places, `sfix_high(6, 3)` returns 3. The
  [conversion](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L4428)
  uses the total width, so `to_sfix(bits, 7, 3)` returns `3 downto -3`.
  LeanVHDL had used the unsigned query formula for both kinds of word.
* In `test_fixed2`, the 18 intentional failures in `FROM_HSTRING` and
  `FROM_OSTRING` matched on time, severity and text. LeanVHDL now records
  the [failed assertions](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L7576)
  as assertions. The [local tests](LeanVHDLTest/Standard/Fixed.lean) check
  this distinction and the width calculations for both operands.
  All 95 groups now complete at 239 ns with 175 identical messages.

Groups 39 and 40 of `test_fixed` exercise `resize` on ascending
`ufixed(-3 to 3)` and `sfixed(-1 to 7)` operands. The package's
[CLEANVEC](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L1550)
raises an assertion error and returns the input if simulation continues.
LeanVHDL now preserves element order when copying the bits into the
descending variable. The signed example recovers 57. An unbounded
literal follows [MINE](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L1535)
instead. Its sentinel index must never become an allocation size.

The `test_fixed` assertions at 42 ns check formatting of a high-impedance
`ufixed(4 downto 1)`. The [fixed-point formatter](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L7388)
delegates the integral digits to [STD_LOGIC_1164](LeanVHDL/Standard/VHDL2008/IEEE/StdLogic1164.lean#L1357).
That function pads a leading partial group with `Z` when its first bit is
`Z`. Zero padding produced `XZ.Z` for `"ZZZZ"` in octal. Both octal
and hexadecimal should give `ZZ.Z`. A group containing both `Z` and
zero still gives `X`.

Group 107 of `test_fixed` calls `resize(arg => usc & "000", ...)`.
LeanVHDL originally passed on the five elements without their bounds.
Under [§9.2.5](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=139)
a nonempty concatenation takes its left bound and direction from
the index subtype of the result's base array type. For `ufixed`
that gives an ascending range starting at `INTEGER'LEFT`. Preserving
that range lets the package detect the unbounded operand. It also
keeps the allocation proportional to the five actual elements.

After the last group ran, the transcript comparison caught a missing
warning at 24 ns. [HREAD](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L7207)
and [OREAD](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L6983)
can discard nonzero fractional bits while returning a valid value.
The overload without `GOOD` raises an assertion warning unless
`no_warning` is set. Invalid leading padding instead causes a read
failure. The [local regressions](LeanVHDLTest/Standard/Fixed.lean)
check both the retained bits and the unread suffix of the line.

The [complete rerun](tests/IEEE/exploratory.md) finished all 167 groups at
167 ns. All 332 messages matched in timestamp, kind, severity, text and
order, including the 97 reports for unbounded arguments. The runner
compares simulator output after linking, so linker diagnostics are
outside this count.

The [alias and slice cases](LeanVHDLTest/Simulation/Arrays.lean) check
the index mapping independently. Both tools also completed groups 3
and 4 of `test_fixed3` in isolation, using the original signed and
unsigned resize processes. Their local `rewrap` procedures declare
`ex` with the bounds of `actual` and the storage of `expected`.
The markers at 1 ns and 2 ns and the completion note agreed. The
automated probe now covers the first 23 groups with all 32 messages
matching. It removes the `fileio` process. With the file process present,
both simulators complete all 68 groups with 121 matching messages. This
exposed a LeanVHDL bug in fixed-point text input. A generic read error
hid the distinction between incomplete fields and invalid digits.
The reader now preserves the package's message, severity and distinction
between a report and an assertion. The overload with `GOOD` consumes the
offending character without emitting the diagnostic.

The [floating-point adapter](LeanVHDLTest/Differential/Upstream/Unsigned.lean)
keeps the original assertion bodies. For `test_fphdl128` it substitutes
markers for the VUnit setup and cleanup. Six benches use the worker
selector and retain their original `MATH_REAL` imports. The 16-bit bench
loads `float_noround_pkg` and `test_fphdl` uses `float_roundneg_pkg`.
Both tools produced these results.

| Bench | Active groups | Notes including completion | Warnings | Errors |
| --- | ---: | ---: | ---: | ---: |
| `test_fphdl128` | 1 | 2 | 0 | 0 |
| `test_fphdl16` | 5 | 6 | 0 | 0 |
| `test_fpfixed` | 4 | 5 | 0 | 0 |
| `test_fphdl` | 14 | 15 | 0 | 0 |
| [`test_fphdl64`](tests/IEEE/test_fphdl64.md) | 20 | 21 | 0 | 0 |
| [`test_fp32`](tests/IEEE/test_fp32.md) | 39 | 40 | 2 | 12 |
| [`test_fphdlbase`](tests/IEEE/test_fphdlbase.md) | 86 | 87 | 0 | 82 |

All 272 messages matched in time, kind, severity, text and order. The
last two benches deliberately trigger package diagnostics and continue
after errors. The selector for
`test_fphdlbase` must lower `start_fromstrtest` after each completion
so the next assignment produces an event. The 14 groups of
`test_fphdl` reached the completion report at 158 ns in both tools.

The 20 groups of `test_fphdl64` include the subtraction at shift −45.
The [typed REAL rounding rule](#textio-and-real-arithmetic) corrected
the one-bit difference in its reference expression. Neither the test
operand nor the expected result was changed.

The seventh group of `test_fphdlbase` supplies the unbounded literal
`"00000000"` to addition with `t7 : float(3 downto -3)`. The embedded
[range helper](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L1089)
reports an error and [ADD](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L1757)
returns unknown bits. LeanVHDL previously treated the unbounded array
as a scalar. The [recovery test](LeanVHDLTest/Standard/Floating.lean)
now checks both orders. Both tools report the same error and continue
with `X:XXX:`. An ascending array with a declared left index, such as
`float(-3 to 3)`, instead triggers the bad-range diagnostic in CLASSFP.

Group 67 tests the matching operators with unknown and weak bits.
The [float body](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L3121)
resizes each operand and compares two `STD_ULOGIC_VECTOR` values. In
`"0000-00L" ?/= "0U00100H"`, the last pair differs, so the result is
`'1'` even with the earlier `'U'`. LeanVHDL had delegated to the
[unsigned overload](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean#L4399),
which returns `'U'` as soon as it sees that state. The float evaluator now
combines individual matches with logical AND before applying negation.
The [regression](LeanVHDLTest/Standard/Floating.lean) also checks the
case where no definite mismatch masks an unknown bit.

### Math package decisions

The [IEEE adapter](LeanVHDLTest/Differential/Upstream/Unsigned.lean)
drives the original worker signals. It replaces VUnit's checks with
VHDL assertions on the same error calculations and thresholds.
`real_tests` passed all 31 groups and produced 33 notes in each tool.
`complex_tests` passed all 58 groups with 59 notes in each tool.
The report times and text agreed. These tests check accuracy without
requiring identical approximations.

[IEEE Std 1076-2008 §16.6](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=289)
defines these packages through the mathematical functions and their
declarations. The supplied bodies give implementation guidance.
Special values and invalid arguments have specific rules in §16.6(e–h).
The [native benches](LeanVHDLTest/Standard/Math.lean) check both.

| Case | GHDL 6.0.0 LLVM | LeanVHDL decision |
| --- | --- | --- |
| `sin(math_pi_over_4)` and `arctan(1.0)` | Approximately 0.7071067769742574 and 0.7853981574403700. The supplied body uses finite CORDIC iterations. | ✓ Use binary64 elementary functions, approximately 0.7071067811865475 and 0.7853981633974483. Both tools meet the upstream accuracy tests. |
| `sqrt(2.0)` | The iterative approximation prints 1.414213562373095. | ✓ The binary64 square root prints 1.4142135623730951. Both satisfy the accuracy test. |
| `exp(710.0)` | The guideline body issues a note and returns `REAL'HIGH`. | ✓ The [declaration](LeanVHDL/Standard/VHDL2008/IEEE/MathReal.lean#L359) explicitly excludes inputs above `log(real'high)`. Treat this as a domain error under §16.6(f) and return the same limit if execution continues. The [live test](LeanVHDLTest/Differential/Math.lean) checks that exact severity difference. |
| `get_principal_value(-math_pi)` | Returns `math_pi`. | ✓ Round the package constants once to binary64. The last decimal digit of the quoted two-pi constant previously caused an extra subtraction of one turn. |
| Zero polar magnitudes at angles 0.0 and 1.0 | Equal. | ✓ The explicit [polar equality](LeanVHDL/Standard/VHDL2008/IEEE/MathComplex.lean#L1168) hides predefined record equality. |
| `test_fphdl64` subtraction at shift −45 | With `t := 1.0/3.0`, `a := to_float(t,11,52)` and `b := scalb(a,-45)`, both `a-b` and `to_float(t-to_real(b),11,52)` give `3FD55555555554AA`. | ✓ Round `t` when evaluating its typed REAL initializer. Keeping the exact third until the final conversion produced `3FD55555555554AB`. The [scalar precision rule](#textio-and-real-arithmetic) handles the original expression without changing the reference input. |

The grouped floating-point reads in `test_fp32` exposed another
implementation bug. The [package body](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L6553)
aligns the digits of `157.4de_f00` around the point. In
`1:57:4de_f00` it reads a separate sign first. LeanVHDL previously
discarded the separators and packed both as ordinary digits. Both
tools now read `ABA6F780` in the [focused regression](LeanVHDLTest/Standard/Math.lean).
The original `test_fp32` reaches completion at 39 ns. All 54 messages
agree on time, kind, severity and text. Four intentional OREAD failures
previously lost their diagnostic details. The
[decoder](LeanVHDL/Standard/Floating/Text.lean) now retains the unread
suffix and distinguishes a short field, an invalid sign and a failed
digit read. The overload without GOOD reports the same text as the
[supplied body](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L6325).
The overload with GOOD returns false without reporting the failure.

### Numeric package decisions

The [native fixtures](LeanVHDLTest/Standard/NumericFamilies.lean) cover
these cases independently of the external source tree.

| Case | What determines the result | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| `BIT_VECTOR` values `"0101"` and `"101"` | [§12.4(b)](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=205) gives the explicit use-visible homograph precedence over the implicit one. | Unequal by default, equal with `NUMERIC_BIT_UNSIGNED`. | ✓ Select the explicit wrapper only when visible. |
| `find_leftmost` on `"1101"` at `7 downto 4` | The wrapper converts an unconstrained array. The search returns an index into the actual range. | 7 for both wrappers. | ✓ Preserve the actual bounds. The initial Lean implementation returned 3 after rebasing the vector. |
| Continue after division, `rem` or `mod` by zero | The [BIT body](LeanVHDL/Standard/VHDL2008/IEEE/NumericBit.lean) and [logic body](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean) differ in the value available after the error. | Three assertion errors per bench. Results `0000` and `XXXX` respectively. | ✓ Retain each error and the corresponding result unless the severity limit stops the run. |
| Ordered matching with `'-'` | The comparison in `NUMERIC_STD` reports an error for each of `?>`, `?>=`, `?<` and `?<=`. | Four errors per logic bench. | ✓ Compare all four reports and check completion at the failure threshold. |

### Fixed-point package decisions

The [native tests](LeanVHDLTest/Standard/Fixed.lean) use an integer
rounding model for 6,944 conversions. The [GHDL runner](LeanVHDLTest/Differential/Fixed.lean)
compares 44,088 fields across 2,004 ordered operand pairs, 315
mixed-operand results, 2,604 REAL conversions and 1,701 logic results.
The scaled operands cover nine pairs of ranges for each signedness.
The comparisons retain the binary point and include diagnostics.

| Case | What determines the result | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| `narrow.to_string(narrow.resize(a, 2, 0))` | [§12.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=203) hides the implicit array homograph when the explicit function is declared. Selection cannot make the hidden declaration visible. | Analysis finds both `TO_STRING` declarations at lines 68 and 1275 of `fixed_generic_pkg.vhdl`. Four selected calls are ambiguous. | ✓ Select the explicit fixed-point function. Compare the same two instances through `to_string(narrow.to_slv(...))` as a control. |
| `to_integer` of `"100"` at `−1 downto −3` with truncation | The [fixed body](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L4655) resizes to one signed bit. The [numeric body](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean#L4800) adds positive 1 at that width while converting −1. | Warns that `TO_SIGNED` truncated, then returns −1. | ✓ Preserve the nested warning. The first implementation decoded the integer directly and missed it. |
| Saturating `resize` of `"1L01"` and `"H000"` from `1 downto −2` to `0 downto −1` | [RESIZE](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L4779) uses reductions over the discarded positions. Weak zeros and ones participate. | Signed `1.0` and unsigned `1.1` respectively. | ✓ Use the reduction semantics. Testing only for literal `0` and `1` preserved the wrong bits. |
| Signed −1 modulo zero and reciprocal of zero, with both operands at `1 downto −2` | [MODULO](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L2304) resizes the signed remainder after the unsigned error. [RECIPROCAL](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L2139) drops a high bit from the saturated quotient. | Reports errors, then yields `10.00` and `1111.1` at the failure threshold. | ✓ Keep the distinct post-error values and stop earlier if the severity limit requires it. |
| `ufixed` divided by REAL −0.5 | The [conversion](LeanVHDL/Standard/VHDL2008/IEEE/FixedGenericPkg.lean#L4028) reports a negative argument and yields zero before division. | Two error reports in evaluation order. | ✓ Keep both messages at the operation's simulation instant. |

The selected-name exception is restricted to the four ambiguous calls
and the two expected declarations on GHDL 6.0.0. Other analysis failures
fail the comparison. If GHDL accepts the source, the driver compares the
original reports as well as the control.

### Floating-point package decisions

[IEEE Std 1076-2008 §16.11(b)](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=298)
makes the supplied package body and instantiation authoritative for
simulation. This matters when an intermediate register changes the last bit.
The [seven-bit sweep](LeanVHDLTest/Differential/Floating.lean) checks all
16,384 ordered pairs for 11 operations. The
[native tests](LeanVHDLTest/Standard/Floating.lean) separately compare
addition, subtraction and multiplication against an integer grid for all
112 finite encodings, including signed zeros.

| Case | What determines the result | GHDL 6.0.0 | LeanVHDL decision |
| --- | --- | --- | --- |
| `realBoundary` and `test_fphdl128` | [§5.2.5][real] permits implementation-dependent REAL precision. [TO_FLOAT](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L3578) receives an already evaluated REAL. | REAL one-third widened to binary128 ends in zeros. Direct binary128 division retains the repeating bits. | ✓ Use binary64 at the package's REAL boundary. Preserve direct binary128 precision. |
| `classfp` and `finite` in `exceptions` | [CLASSFP](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L1594) treats the leading payload bit as NAN. [FINITE](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L5914) tests for the two infinity classes. | `nanfp` is `7FC00000`, `qnanfp` is `7F800001` and `finite(pos_inffp(...))` is true. | ✓ Follow the VHDL-2008 bodies including their naming conventions. |
| `copysign` with +1 and −1 in `copy` | [COPYSIGN](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L5587) returns a concatenation. Its ascending range starts at INTEGER'LOW. [TO_HSTRING](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L6629) reads indices starting at the low bound. | Direct formatting gives `000001FD`. Assignment to `float32` or conversion via `to_slv` gives `BF800000`. | ✓ Keep the returned direction until assignment reindexes the bits. The initial evaluator copied the operand's descending range. |
| Seven-bit formats, `01 / 20` in hex | [DIVIDE](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L2268) supplies a sticky one to normalization even on a halfway subnormal quotient. | `01` | ✓ Keep that sticky bit. Direct nearest-even rounding gave `00`. |
| Seven-bit `sqrt` of encoding `05` | [SQRT](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L2761) truncates fixed-point Newton iterates before normalization. | `0C` | ✓ Reproduce the intermediate precisions. Rounding an exact square root once gave `0D`. |
| Seven-bit `28 rem 03` in hex | [REMAINDER](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L2669) right-shifts the divisor to align the guard register. | `00` | ✓ Truncate the aligned divisor before taking the integer remainder. Direct rational remainder gave `02`. |
| Seven-bit `reciprocal` of encoding `30` | [RECIPROCAL](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L2116) stores the intermediate exponent at the original signed width. | `38` (positive infinity) | ✓ Preserve the intermediate wrap. An unbounded exponent gave `04`. |
| Widen seven-bit NaN `39` to binary32 | The widening branch of [RESIZE](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L3468) appends zeros to the fraction. | `7F900000` | ✓ Preserve the payload instead of always generating `qnanfp`. |
| Seven-bit `23` to three-bit unsigned | [FLOAT_TO_UNSIGNED](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L1313) first copies the leading bit and two fraction bits, then appends guard bits. | `010` | ✓ Drop the low source bit before rounding. Rounding the full value gave `011`. |
| Seven-bit `20` to `sfixed(1 downto -1)` with truncation and wrap | [TO_SFIXED](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L4453) limits the magnitude before restoring the sign and calling fixed `resize`. | `01.1` | ✓ Clamp the temporary field first. Applying wrap directly gave `10.0`. |

The initial `add` and `mac` implementations also lost the aligned register's
low bit on large exponent differences. The [package adder](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L1849)
combines discarded bits into that position. [MAC](LeanVHDL/Standard/VHDL2008/IEEE/FloatGenericPkg.lean#L2511)
aligns the unrounded product and the addend before unsigned addition or
subtraction. The comparison suite exercises explicit zero guard bits,
directed rounding and cancellation. The floating-point runner has no
accepted discrepancy filter.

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
lake exe ghdl_tests audit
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
observations on the LLVM build identified above. Sixteen of 18 fixtures
matched exactly, including all three [Gray code signals](LeanVHDLTest/Examples/LeanFiles/Arrays/GrayCode.lean). The transaction indicator had opposite polarity at every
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

[generic-header]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=32
[generic-signature]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=40
[association]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=97
[generic-map]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=98
[generic-types]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=90
[generic-packages]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=91
[package-bodies]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=46
[lrm]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf
[real]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=56
[textio]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=287
[config]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=30
[sources]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=83
[ports]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=94
[arrayattrs]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=257
[delays]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=259
[wait]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=161
[concurrent]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=190
[direct]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=191
[initial]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=236
[cycle]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=237
[implicit]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=233
[physical]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=54
[read]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=286
[representation]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=75
[separator]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=242
[numeric]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=296
[multiply]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=143
[convert]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=151
[ordering]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=136
[decimal]: https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=244
