<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# VHDL-2008 conformance inventory

[All test reports](README.md) · [Measured results](Statistics.md) · [Reviewed differences with GHDL](../VHDL2008StandardVsGHDL.md)

This inventory maps [IEEE Std 1076-2008](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=8)
to LeanVHDL source, tests and remaining work. The starting revision is `b24a631`.
The current target excludes PSL and VHPI. The tables retain those rows to
make the scope explicit. A [historical baseline](#checkpoint-20-baseline)
records the starting point for the [language regressions][language].
See the [current comparisons](GHDL/Language.md) and
[reviewed differences](../VHDL2008StandardVsGHDL.md#bit-strings-matching-statements-and-object-names).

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

The [current native tests][language] now cover the cases above, weak levels,
don't-care positions, overlapping choices, illegal selectors and incomplete
coverage. They check a selected variable immediately, signal updates after
the scheduled delay, and all four binary inputs of a synthesized decoder.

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

## Design structure, subprograms and types

| Clause | Status | Implementation and evidence | Remaining work | Checkpoint |
| --- | --- | --- | --- | --- |
| 3.1–3.3 | Tested | [Unit indexing][index] and [hierarchy tests][hier] cover entities, architectures and instance selection. | Review declaration visibility across multiple architectures. | 23 |
| 3.4 | Tested | [Configuration selection][bind] and [rebound][decl] exercise a separate configuration that changes one generic component binding. | Review nested configuration references and cross-library bindings. | 23 |
| 4.1–4.3 | Tested | [Calls][calls] and [subprogram tests][subs] exercise parameters, local objects and suspension. | Review generic subprogram bodies together with §4.10. | 22 |
| 4.4 | Tested | [Generic specialization][index] and [generic subprograms][subs] exercise profile selection. | Check instantiations with overloaded formal and actual names. | 22 |
| 4.5 | Tested | [Overload resolution][sem] resolves the operators in [tc3060][vests] in a focused replay. | Check homographs from multiple package instances. | 22 |
| 4.6 | Tested | [Drivers][drivers] and [resolution][language] cover scalar, array and record resolution. | Review rejected resolution profiles. | 22 |
| 4.7–4.9 | Tested | [Package indexing][index] and [generic tests][generics] cover declarations, bodies and instances. | Review state isolation across nested instantiations. | 22 |
| 4.10 | Tested | [Default conformance](../LeanVHDLTest/ResolvedCore/Semantic.lean) checks changed values, different numeric spellings, omitted defaults and explicit modes. | [Expanded names and result marks](../LeanVHDLTest/Simulation/LanguageCalls.lean) cover package qualification and shadowing. Review overloaded defaults in generic bodies. | 22 |
| 5.1–5.2 | Tested | [Scalar analysis][sem] and [scalar tests](../LeanVHDLTest/ResolvedCore/Scalar.lean) check types and bounds. | Review physical and real limits and representation rules. | 22 |
| 5.3 | Tested | [Composite analysis][sem], [arrays][arrays], [records](../LeanVHDLTest/Simulation/Records.lean) and [aggregates][aggs] exercise bounds and values. | Check nested constraints and null ranges together. | 22 |
| 5.4 | Tested | [Access values](../LeanVHDL/Simulation/Access.lean) and [storage tests][storage] exercise identity and lifetime. | Review dangling and null access diagnostics. | 26 |
| 5.5 | Tested | [File operations](../LeanVHDL/ResolvedCore/Semantic/FileStore.lean), [initializer tests][initTests] and [VESTs file transfers](VESTs/file-execution.md) exercise producers and consumers. | Separate blocked consumers from failures in the producer. | 26 |
| 5.6 | Tested | [Object storage](../LeanVHDL/Simulation/Storage.lean) and [storage tests][storage] exercise protected objects. | Review call and visibility restrictions on protected methods. | 26 |
| 5.7 | Tested | [Scalar conversions][textCases] cover user units, enumeration literals, character arrays and REAL output. | Review remaining whitespace and unit boundary cases. | 25 |

## Component binding

A component declaration describes the interface seen by the instantiating
design. The [default binding code](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L331)
looks for a visible entity of the same name, then checks the library of the
unit containing the declaration. It matches interface names and checks types
and modes. If the binding leaves the architecture unspecified, the elaborator
chooses the [most recently analyzed architecture](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L317)
of the selected entity.

The [configuration tests](../LeanVHDLTest/ResolvedCore/Concurrent.lean#L210)
include an explicit binding from component `other` to entity `work.c(a)` with
renamed generic and port formals. A missing default entity or an explicit
`use open` leaves an unbound instance. See the [hierarchy results](GHDL/Hierarchy.md)
and the [generic rebinding example][decl].

## Declarations, specifications and names

| Clause | Status | Implementation and evidence | Remaining work | Checkpoint |
| --- | --- | --- | --- | --- |
| 6.1–6.2 | Tested | [Type declarations][sem] and [semantic tests][types] check nominal identity. | Review incomplete declarations and completion order. | 22 |
| 6.3 | Tested | [Subtype analysis][sem] and [resolution][language] check nested arrays, record fields and resolver diagnostics. | Review nested unconstrained elements and resolution errors. | 22 |
| 6.4 | Tested | [Object declarations][sem] and [storage tests][storage] cover variables, constants, signals and files. | Audit shared variable restrictions and initialization by scope. | 22 |
| 6.5 | Tested | [LINKAGE tests][decl] and [tc171][vests] exercise association-only port access. Invalid reads and writes fail. | [Port conversions](../LeanVHDLTest/Simulation/PortConversions.lean) cover selected bits and null arrays. Review individual formal subelements. | 23 |
| 6.6 | Tested | [Alias views][language] include indexed objects, scalar subtype checks, slices and two-dimensional arrays. See [tc167 and tc489][vests]. | Review implicit aliases of overloaded members. | 21 |
| 6.7 and 7.2 | Tested | [Attribute tests][language] read instance-specific values and sample a signal before it changes. See [tc98][vests]. | Check interactions with group declarations. | 21 |
| 6.8 | Tested | [Component indexing][index] and [binding tests][hier] exercise component interfaces. | Review local declarations hiding outer components. | 23 |
| 6.9–6.10 | Tested | [Groups][decl] cover templates, repeated classes, nested groups and attributes. | Check overloaded names and additional entity classes. | 23 |
| 6.11 | Missing | The [parser][parser] rejects `default clock is rising_edge(clk)`. | Add clock declarations and verify sampling with a clocked PSL assertion. | 24 |
| 7.1 and 7.3 | Tested | [Instance binding][bind] and [rebound][decl] select specialized candidates by configuration site. | Review binding precedence across nested configurations. | 23 |
| 7.4 | Tested | [Disconnection](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Disconnection.lean) and [guards][guards] exercise null transactions. | Check overlapping specifications and coverage by `others`. | 26 |
| 8.1–8.3 | Tested | [Expanded names][language] distinguish hidden declarations. [tc923][vests] reaches its report. | Review overload selection on longer prefixes. | 21 |
| 8.4–8.5 | Tested | [Indexed aliases][language] and [array tests][arrays] verify reads and writes to the original object. | Audit slices of nested composites. | 21 |
| 8.6 | Tested | [Attribute lookup][attrs] includes user attributes, indexed values and type attributes. [tc852–854][vests] pass. | Review attributes of overloaded signatures. | 21 |
| 8.7 | Tested | [External names](../LeanVHDL/ResolvedCore/Semantic/Concurrent/External.lean) resolve absolute, relative, generated and package paths. [Tests][language] check class, bounds and availability. | Review shared protected object calls and conditional generation. | 21 |

## Expressions and statements

| Clause | Status | Implementation and evidence | Remaining work | Checkpoint |
| --- | --- | --- | --- | --- |
| 9.1–9.2 | Tested | [Operator analysis][sem] and [semantic tests][types] cover operand and result types. | Audit predefined and overloaded operator selection independently of matching statements. | 22 |
| 9.3 | Tested | [Operand analysis][sem], [aggregates][aggs] and [array tests][arrays] cover context and bounds. | [Vector associations](../LeanVHDLTest/Simulation/ArrayAssociations.lean) check runtime lengths. Review nested aggregate ambiguity. | 22 |
| 9.4 | Tested | [Static evaluation](../LeanVHDL/ResolvedCore/Semantic/Eval.lean) and [staticness tests][types] distinguish generic and dynamic expressions. | Check local staticness of choices and limits of constant folding. | 22 |
| 9.5 | Tested | [Literal profiles][callTests] check integer and real overloads, based literals and arithmetic expressions. | Review ambiguity diagnostics for several integer types. | 22 |
| 10.1–10.2 | Tested | [Process execution](../LeanVHDL/Simulation/Process.lean) and [clock tests](../LeanVHDLTest/Simulation/Clocked.lean) cover waits and wakeups. | Check simultaneous timeout and signal events. | 26 |
| 10.3–10.4 | Tested | [Message evaluation][image] and [message tests](../LeanVHDLTest/Simulation/Messages.lean) cover assertions, reporting and severity. | Review message conversions under §16.2. | 25 |
| 10.5 | Tested | [Matching selection][language] schedules a signal update in a process. | Review multiple waveform elements and rejection timing. | 20 |
| 10.6 | Tested | [Selected variable assignments][language] update the variable before the next statement. | Compare nested alternatives and aggregate targets. | 20 |
| 10.7–10.8 | Tested | [Sequential analysis][seq], [procedure calls][subs] and [branches][behavior] exercise calls and control flow. | Review suspension and return across nested branches. | 22 |
| 10.9 | Tested | [Matching cases](../LeanVHDL/ResolvedCore/Semantic/Behavior/Matching.lean) check domains, overlap and coverage. [Tests][language] include weak levels and wildcard selectors. | Review constrained element subtypes. | 20 |
| 10.10–10.14 | Tested | [Statement analysis][seq] and [behavior tests][behavior] exercise loops, `next`, `exit`, `return` and `null`. | Check nested labels and early returns after waits. | 26 |
| 11.1–11.2 | Tested | [Block elaboration][elab] and [guard tests][guards] cover implicit guards. | Review block interfaces and scope boundaries. | 23 |
| 11.3 | Tested | [Sensitivity](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Sensitivity.lean) and [scheduling tests][scheduling] exercise processes and postponed execution. | Review implicit sensitivity through nested calls. | 26 |
| 11.4–11.5 | Tested | [Concurrent and passive calls][callTests] check two input transitions, delayed outputs and rejection of an active entity call. | Review sensitivity across nested aliases. | 26 |
| 11.6 | Tested | [Concurrent selection][language] reacts to a selector change and observes transport delay. | Review guarded selections. | 20 |
| 11.7 | Tested | [Instance elaboration][bind] and [rebound][decl] cover specialized component bindings. | Check configuration references across nested hierarchies. | 23 |
| 11.8 | Tested | [Generated instances][language] have separate signals addressed by generate index. | Review enumeration-valued path segments. | 21 |

## Visibility, design units and execution

| Clause | Status | Implementation and evidence | Remaining work | Checkpoint |
| --- | --- | --- | --- | --- |
| 12.1–12.3 | Tested | [Scopes][names] and [name tests][namesTests] cover declaration order, hiding and inherited visibility. | Check labels and selected names in nested regions. | 21 |
| 12.4 | Tested | [Library and package imports][index] include `use work.all`. See [tc914 and tc992][vests]. | Review hiding across chained imports. | 21 |
| 12.5 | Tested | [Expression typing][sem] and [overload tests][types] use expected types. The focused run of [tc3060][vests] reaches its witness. | Review interactions with universal literals. | 22 |
| 13.1–13.2 | Tested | [Design units](../LeanVHDL/ResolvedCore/Units.lean) and [library tests][namesTests] cover unit lookup across libraries. | Review replacement and dependencies with §13.5. | 26 |
| 13.3–13.4 | Tested | [Context indexing][index] and [context tests][namesTests] cover references, cycles and leakage between units. | Review restrictions on nested references and library names. | 21 |
| 13.5 | Tested | [Batch indexing][index] selects the latest unit and reanalyzes dependents. [Replacement tests][decl] and [tc717 and tc719][vests] exercise this behavior. | Check replacement with changed dependencies within a single file. | 26 |
| 14.1–14.3 | Tested | [Hierarchy elaboration][elab] and [generic tests][generics] cover generic maps and instance-specific headers. | Check specialization across configuration boundaries. | 23 |
| 14.4 | Partial | [Elaboration evaluation](../LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean) preserves four successful assertions in [tc17][vests]. | The [initializer tests][initTests] cover local matrix writes, signal sampling, package constants, protected calls and shared file cursors. Check the effect of a severity cutoff on later file writes and review effects in bounds and generic defaults. | 26 |
| 14.5–14.6 | Tested | [Process objects](../LeanVHDL/Simulation/Objects.lean) and [call tests][subs] exercise local storage and call frames. | Review lifetime across suspension, recursion and re-entry. | 22 |
| 14.7 | Tested | [Scheduler](../LeanVHDL/Simulation/Scheduler.lean), [scheduling tests][scheduling] and [timed comparisons](GHDL/Timed.md) cover delta cycles, transactions and postponed processes. | Review simultaneous events, implicit signals and end-of-run conditions. | 26 |

## Lexical elements and predefined environment

| Clause | Status | Implementation and evidence | Remaining work | Checkpoint |
| --- | --- | --- | --- | --- |
| 15.1–15.4 | Tested | [Lexer][lexer] and [frontend tests][parserTests] exercise delimiters, source spans and extended identifiers. | Review character repertoire, identifier equivalence and separator rules. | 26 |
| 15.5–15.7 | Tested | [Literal analysis][sem] and [parser examples](../LeanVHDLTest/Frontend/Parser.lean#L96) include based numbers, strings and character literals. | Check malformed separators, boundaries and contextual typing. | 22 |
| 15.8 | Tested | [Expansion](../LeanVHDL/ResolvedCore/Semantic/BitString.lean) and [tests][language] cover B/O/X, U/S, D, lengths, extension, truncation and character replication. | The implementation bounds expansion at 100,000 characters. | 20 |
| 15.9–15.10 | Tested | [Lexer][lexer] and [tests][parserTests] cover comments, line endings and quotation boundaries. | Review reserved words in extended syntax. | 26 |
| 15.11 | Partial | [Directive tests][parserTests] preserve ordinary tool lines during lossless lexing and reject malformed identifiers. | See §24.1 for protected input. | 26 |
| 16.1–16.2 | Tested | [Name attributes](../LeanVHDL/ResolvedCore/Semantic/Concurrent/NameAttributes.lean) preserve subprogram signatures and [local paths][callTests]. [Scalar conversions][textCases] include user-defined physical types, descending ranges, null ranges and checks on both operands and results. | Review paths through nested package bodies and generated scopes. | 21, 25 |
| 16.3 | Tested | [STANDARD bootstrap](../LeanVHDL/Standard/Bootstrap.lean) and [bootstrap tests](../LeanVHDLTest/Standard/Bootstrap.lean) exercise predefined declarations. | Check each implicit operation and type limit against the 2008 edition. | 25 |
| 16.4 | Tested | [TEXTIO tests](../LeanVHDLTest/Standard/TextIO.lean) and [formatted WRITE][textCases] check streams, field layouts and FORMAT. [Initializer tests][initTests] check two-line transfer and failed READ with GOOD. | Check further malformed fields and line length limits. Optional hexadecimal REAL conversions are unavailable. | 25 |
| 16.5 | Tested | [Execution](../LeanVHDL/Simulation/Execute.lean#L138) and [termination tests](../LeanVHDLTest/Simulation/Termination.lean) cover `stop` and `finish`. | Review resolution reporting and termination status propagation. | 25 |
| 16.6 | Tested | [Math operations](../LeanVHDL/Standard/MathReal.lean), [real](IEEE/REAL_TESTS.md) and [complex](IEEE/COMPLEX_TESTS.md) cases cover mathematical functions. | Review accuracy, domain errors and implementation-dependent bounds. | 25 |
| 16.7 | Tested | [Logic operations](../LeanVHDL/Standard/LogicOperations.lean) and [logic tests](../LeanVHDLTest/Standard/Logic.lean) exercise multivalue logic. | Review the full overload set and resolution tables. | 25 |
| 16.8 | Tested | [Numeric operations](../LeanVHDL/Standard/NumericStd.lean), [NUMERIC_STD](IEEE/ieee.md) and [NUMERIC_BIT](IEEE/ieee-bit.md) cover arithmetic packages. | Distinguish rejected testbench syntax, package assertions and incorrect returned values. | 25 |
| 16.9 | Tested | [Embedded contexts](../LeanVHDL/Standard/VHDL2008/IEEE) and [numeric family tests](../LeanVHDLTest/Standard/NumericFamilies.lean) use both IEEE contexts. | Check exact declarations imported and hidden in each context. | 25 |
| 16.10 | Tested | [Fixed-point operations](../LeanVHDL/Standard/Fixed) and [fixed-point cases](IEEE/test_fixed2.md) exercise arithmetic and conversions. | Compare generic policy combinations and boundary rounding. | 25 |
| 16.11 | Tested | [Floating-point operations](../LeanVHDL/Standard/Floating) and [floating-point cases](IEEE/test_fphdl.md) exercise arithmetic and conversions. | Review exceptional values, rounding and nondefault formats. | 25 |

## Interfaces and directives

The [remaining clauses and annexes](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=12)
include the VHDL Procedural Interface (VHPI). The five [VHPI directory tests](GHDL/Syntax-vhpi.md)
only parse VHDL source. They never load a foreign library or call a VHPI function.
The repository has no VHPI implementation or executable VHPI tests at the baseline.
VHPI is outside the current conformance target. Protect directives remain in scope.

| Clause | Status | Evidence needed |
| --- | --- | --- |
| 17.1–17.4 | Missing | Declare capability sets and test handle identity and lifetime. |
| 18.1–18.4 | Missing | Query properties, traverse relationships and look up objects by name. |
| 19.1–19.18 | Missing | Map language objects and simulation state to the VHPI information model. |
| 20.1–20.10 | Missing | Check registration and phase transitions across the tool lifecycle. |
| 21.1–21.3 | Missing | Register, trigger, disable and remove callbacks in the specified phases. |
| 22.1–22.6 | Missing | Read, format and update values and schedule driver transactions. |
| 23.1–23.35 and normative Annex B | Missing | Compile a client against the header and check each applicable entry point and error result. |
| 24.1 | Partial | [The lexer][lexer] stops at PROTECT with a source diagnostic. [Tests][parserTests] check the position. No encryption or decryption service is configured. |

[§24.1.1](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=444)
leaves the choice to perform envelope processing to the implementation.
LeanVHDL preserves vendor directive lines as trivia. It rejects protected
input before interpreting any payload as VHDL. This check gives no
evidence of envelope processing or validation of individual keywords.

Annexes A and C–J are informative. Use them as review aids. Track synthesis
package semantics under §16.8 separately from technology mapping and netlist
generation.


[callTests]: ../LeanVHDLTest/Simulation/LanguageCalls.lean
[initTests]: ../LeanVHDLTest/Simulation/Initialization.lean
[decl]: ../LeanVHDLTest/Simulation/Declarations.lean
[textCases]: ../LeanVHDLTest/Simulation/ScalarText.lean
[language]: ../LeanVHDLTest/Simulation/Language.lean
[index]: ../LeanVHDL/ResolvedCore/Index.lean
[names]: ../LeanVHDL/ResolvedCore/Names.lean
[sem]: ../LeanVHDL/ResolvedCore/Semantic/Analyze.lean
[attrs]: ../LeanVHDL/ResolvedCore/Semantic/Analyze.lean
[seq]: ../LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean
[select]: ../LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean#L272
[concurrent]: ../LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean
[elab]: ../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean
[bind]: ../LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L452
[drivers]: ../LeanVHDL/ResolvedCore/Semantic/Concurrent/Drivers.lean
[lexer]: ../LeanVHDL/VHDLFrontEnd/Lexer.lean
[parser]: ../LeanVHDL/VHDLFrontEnd/Parser.lean
[calls]: ../LeanVHDL/Simulation/Subprogram.lean
[image]: ../LeanVHDL/Simulation/Process.lean
[parserTests]: ../LeanVHDLTest/Frontend/Parser.lean
[types]: ../LeanVHDLTest/ResolvedCore/Semantic.lean
[namesTests]: ../LeanVHDLTest/ResolvedCore/Names.lean
[hier]: ../LeanVHDLTest/ResolvedCore/Concurrent.lean
[behavior]: ../LeanVHDLTest/ResolvedCore/Behavior.lean
[subs]: ../LeanVHDLTest/Simulation/Subprograms.lean
[signals]: ../LeanVHDLTest/Simulation/Signals.lean
[generics]: ../LeanVHDLTest/Simulation/Generics.lean
[storage]: ../LeanVHDLTest/Simulation/Storage.lean
[arrays]: ../LeanVHDLTest/Simulation/Arrays.lean
[aggs]: ../LeanVHDLTest/Simulation/Aggregates.lean
[guards]: ../LeanVHDLTest/Simulation/Guards.lean
[sequential]: ../LeanVHDLTest/Simulation/Sequential.lean
[scheduling]: ../LeanVHDLTest/Simulation/Scheduling.lean
[vests]: VESTs/compliant.md
