<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Concurrent analysis and hierarchy elaboration

Import `LeanVHDL` and use the `LeanVHDL.ResolvedCore.Semantic.Concurrent` namespace.
The existing scalar API remains available separately.

`analyzeFiles` checks every concurrent source region, including inactive generate
alternatives. `elaborateProgram` can reuse that analyzed program for different
`Top` selections and named generic values. A top may name an entity or a
configuration. `Limits` bounds hierarchy size/depth, composite expansion, and
elaboration-time evaluation; exhausting a bound is a diagnostic, not success.

`Program` contains typed templates, binding rules, and configurations. `Design`
contains instantiated regions, instance-qualified nominal types, concrete subtype
bounds, initialized objects, explicit scalar port connections, processes, and
drivers. Source expressions retain declaration IDs; `BoundExpr` carries the
instance in which a connection expression must be interpreted. Entity instances
start fresh lexical environments, so their expressions cannot accidentally see
the caller's locals. Generate-local types acquire different identities in each
iteration. Package types retain a common identity.

Implemented concurrent forms include ordinary/postponed processes, simple,
conditional and selected assignments, assertions, procedure calls, blocks with
headers and GUARD, component/direct-entity/configuration instantiations, and
for/if/elsif/else/case generates. Bounds and generate choices specialize per
instance. Null and descending ranges, enumeration parameters, opposite array
directions, scalar/record/array connections, individual formal associations,
input expressions, defaults, and open outputs are represented and checked.
Explicit `inertial` input actuals create anonymous-signal processes even for a
constant actual. Concurrent process sensitivities retain the standard's inputs,
excluding transaction times and assertion report/severity expressions.

Binding supports named architectures, the most recently analyzed default
architecture, default component/entity interface matching, configuration
specifications, configuration declarations, `all`/`others`/label selections,
explicit generic/port maps, incremental bindings, nested component/block
configurations, and generate value/range/alternative selections. Source-list
order defines which entity/configuration declarations have been previously
analyzed for an explicit reference. Default component binding is deferred until
elaboration. This is a batch library model, not an implementation of library
replacement, obsolescence, or incremental reanalysis.

Driver checking retains scalar subelements and each intervening port boundary.
Different assignments by one process share its driver. Disjoint static
subelements can have different drivers; a dynamic selector uses its longest
static prefix. Procedure signal-parameter aliases are followed. A resolved output
port may combine several internal drivers while acting as one source of its
actual. Unresolved formals and actuals are checked independently. Force,
release and `unaffected` alone create no ordinary assignment drivers.
A guarded assignment can disconnect a driver even when its enabled
waveform is `unaffected`. The [disconnection analyzer](Disconnection.lean)
expands the applicable specification into one delay per scalar leaf.
See [guarded signals](../../../../CompilationPipeline.md#guarded-signals)
for the execution order.

`validateProgram` and `validateDesign` check coverage, scopes, ownership,
instance-qualified types, bounds, initial values, aliases, hierarchy selection,
process sensitivity, and driver/source consistency. `CheckedDesign.wellFormed`
proves acceptance by this structural checker. It is **not** a theorem that the
compiler preserves VHDL execution semantics or that the circuit satisfies timing.

## Tests and conformance boundaries

Run `lake exe concurrent_tests` for the native suite. See the
[optional comparison rules](../../../../LeanVHDLTest/Differential/README.md#concurrent-comparison-rules)
for the differences between language requirements and the external tool’s behavior.

The declaration/expression/sequential analyzer's limitations still apply.
Notably, this does not implement generic types/subprograms/packages, matching
selected assignments, aggregate assignment targets, linkage-mode semantics,
external names, PSL or analysis of all standard package bodies.
The simulator manages file handles, access values and protected objects
when it initializes the elaborated hierarchy. Elaboration-time user-function execution currently
supports a bounded pure-function subset; impure initialization, arbitrary
subprogram effects, and all composite function-return bounds are not complete.
`STD.ENV.FINISH` and `STOP` overloads have explicit trusted termination-effect
summaries, not invented VHDL bodies. Unsupported constructs produce diagnostics. This is therefore a substantial
general elaborator, **not complete VHDL-2008 concurrent support**.

The [simulator](../../../Simulation/Scheduler.lean) consumes the checked
hierarchy. Block guards update before processes resume. An ordinary
assignment driver retains its identity when a null transaction disconnects
it. [Force and release](../../../../CompilationPipeline.md#force-and-release)
operate on the signal's driving and effective values independently.
