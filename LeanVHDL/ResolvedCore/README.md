<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Resolved core

LeanVHDL resolves source declarations, checks statement bodies and builds
an instance hierarchy. Import `LeanVHDL` for the public API.

**For VHDL-2008 simulation**, start with [`Simulation.runFiles`](../Simulation.lean)
or `LeanVHDL.trace`. Both use the general semantic pipeline. The separate
[scalar API](#current-scalar-elaboration-subset) accepts a narrower set of
designs. Its restrictions apply only to callers of that API. The
[clause inventory](../../tests/VHDL2008Conformance.md) links to implementation
code and the [audit](../../tests/ConformanceAudit.md#port-conversions-package-bodies-and-time-resolution)
records the examples behind recent fixes.

## General concurrent analysis and elaboration

`Semantic.Concurrent.analyzeFiles` checks concurrent templates.
`Semantic.Concurrent.elaborateFiles files top` returns an independently checked
general hierarchy. The simulator uses this hierarchy.
It specializes generics and subtype bounds; expands blocks and all three generate
forms; binds entities/components/configurations; preserves process suspension and
transaction delays; and checks scalar connections and signal sources at port
boundaries. See [the concurrent-stage documentation](Semantic/Concurrent/README.md)
for the data model, supported forms and limitations.

## General declaration and scope foundation

`indexFiles files` collects library units and
nested declaration regions without selecting a top or instantiating a circuit.
It supports logical libraries, packages and bodies, entities/architectures,
context declarations/references, use clauses, generic/port/parameter names,
subprogram regions, process locals, record fields, enumeration literals,
physical units, and loop/generate regions. Source bodies, initializers, type
marks, and symbolic generic defaults remain in their CSTs for later analysis.
Package/context dependencies are traversed explicitly and dependency cycles
produce diagnostics. Architecture names are scoped to their primary entities;
equal primary names in different logical libraries remain distinct. The last
version of a unit in the batch replaces earlier versions. The analyzer
rebuilds the dependency graph and checks all retained sources. Each batch
has its own library state.

`Names.Environment` is independent of the old instance/object tables. It uses
stable `DeclId`/`ScopeId` references and structured name designators, including
operator symbols and case-sensitive character literals. Extended identifiers
are never split at embedded dots. Lookup handles lexical hiding, overload
profiles, selected names, direct/use visibility, ambiguity, and nominal-type
profile selection. Pending overload profiles are explicit and cannot be guessed.
Visibility points preserve declaration order, including enclosing declarations
visible when a nested scope opens. During an ordinary object declaration,
`Point.hidden` excludes the names being introduced. An outer `seed` is
already hidden inside `variable seed : integer := seed;` and the new
variable is not yet visible. See the [initializer tests](../../LeanVHDLTest/ResolvedCore/Semantic.lean).
Package use clauses are not implicitly re-exported as package members.

`Units.Index.validate` checks ownership, source spans, visibility points and
dependency order. Each source unit follows its prerequisites in `index.units`.
A single-member import records the owning package as a dependency and keeps
the selected member in the use clause.

`index.packageLinks` connects each formal package and package instance to its
generic template. Its declaration site retains the original generic map.
The [ordinary indexer](Index.lean) specializes generic packages when it
binds their actuals. [`indexStandardFiles`](../Standard/README.md#indexing-the-quoted-standard-package)
supports catalog inspection without specialization. In that mode,
`Units.Index.pending` can retain unbound maps. Analyzing the entire
unspecialized catalog stops at one of these maps. The
[catalog regression](../../LeanVHDLTest/Standard/Index.lean) checks that
diagnostic separately from ordinary design execution.

The ordinary `indexFiles` path appends the embedded STD.STANDARD declaration,
loads STD.TEXTIO when mentioned and adds the quoted IEEE.STD_LOGIC_1164
declaration, body and TEXTIO dependency for designs using logic.
Designs using IEEE.NUMERIC_STD also get its declaration and body. [`indexStandardFiles`](../Standard/README.md#indexing-the-quoted-standard-package)
builds a separate declaration index from the quoted STD.STANDARD package and
other supplied units. `Semantic.analyzeIndex` checks the declarations in
either index. `Semantic.Concurrent.elaborateIndex` preserves the selected
package environment when elaborating a top entity.

The [test fixtures](../../LeanVHDLTest/ResolvedCore/Fixtures.lean) include a package body,
nested scopes and a waiting process.

The existing scalar pipeline now carries this index in `Analysis.unitIndex` and
also exposes separate entry points:

```lean
-- analyze files : Result Analysis             -- existing scalar interface pass
-- elaborateAnalyzed analysis top : Result CheckedDesign
```

A caller can reuse a scalar analysis for several top or architecture
selections. That API resolves architecture and process expressions as it
instantiates the hierarchy. The general pipeline below checks statement
bodies before selecting the active instances.

## General type/subtype and expression analysis

`Semantic.analyzeFiles : List SourceFile → Result Semantic.Library` resolves
declarations without selecting a top or instantiating hardware.
`Semantic.analyzeIndex` reuses an existing index. `Semantic.analyzeCheckedFiles`
returns a `CheckedLibrary` carrying evidence that the independent validator
accepted the result. Import `LeanVHDL` for these APIs.

```lean
open LeanVHDL.ResolvedCore
-- Semantic.analyzeCheckedFiles files : Result Semantic.CheckedLibrary
-- Semantic.analyzeExpression library point expressionCST expectedSubtype
--   : Result (Semantic.Expr × Semantic.Library)
-- Semantic.analyzeSubtype library point subtypeCST
--   : Result (SubtypeId × Semantic.Library)
```

Expression/subtype queries return an updated library because inferred bounds can
create new constrained subtypes. Use a `Names.Point` from the indexed source
region, such as `Region.statementsAt`, to preserve lexical visibility. The typed
name environment is `library.names`; `library.index.names` is the original index
and still contains pending profiles. `library.pendingBodies` conservatively lists
unit bodies awaiting the statement pass. Passing declaration analysis does not
assert that their statements are legal or executable.

Implemented declaration/expression analysis includes:

- Nominal enumerations, integer/real and physical types, scaled physical units,
  constrained/unconstrained arrays, records, access types, and file
  objects. File opening takes place during elaboration or execution. Incomplete types can be completed for access-mediated recursion.
- Separate base types, first subtypes, constraints, inherited resolution
  descriptors, and scalar and array element resolution indications. Intermediate arithmetic uses base subtypes. Array bounds retain
  their direction and expressions; generic defaults are never substituted as
  actual generic values. Constants can infer array bounds from their initializer.
- Object classes and modes; subprogram parameter/result profiles and defaults;
  matching subprogram specifications to bodies in the same region or package
  body; package members and multiple logical libraries.
- Aliases of subprograms, operators and enumeration literals. A signature
  selects a single target by parameter and result base types at the alias
  declaration. A signature without `return` selects a procedure. Calls use
  the target declaration directly, including its formal names, modes and
  defaults. Two aliases with the same name and profile may denote the same
  subprogram. Distinct targets with that profile conflict in the same scope.
  Ordinary object aliases cannot introduce overloads.
- Contextual numeric/character/string and B/O/X, signed, unsigned and decimal bit strings with optional widths.
  predefined and user overload selection; positional/named/default calls;
  qualification and related-type conversions; field selection, explicit/implicit
  access dereference, indexing, slicing, allocators, record aggregates, and
  multidimensional array aggregates. The [aggregate tests](../../LeanVHDLTest/Simulation/Aggregates.lean)
  check shape, direction, choice overlap and coverage.
- Scalar/array bound attributes, discrete position/successor attributes,
  image/value attribute typing, and selected signal history attributes. Signal
  attributes remain dynamic. Constant evaluation supports the implemented pure
  primitives and static selections, including typed binary64 rounding. The [elaboration evaluator](Semantic/Concurrent/Evaluate.lean)
  and [simulator](../Simulation/Process.lean) also execute user functions.
  [Scalar text tests](../../LeanVHDLTest/Simulation/ScalarText.lean) cover
  `'image` and `'value`.

`Semantic.Expr` refers to source `DeclId`s, with nominal type, optional subtype,
source origin, staticness, and selected callable references. It does not contain
instance-specific object IDs. A required dynamic subtype check remains explicit
as `Term.checkSubtype`; a symbolic bound is not discarded because it cannot yet
be evaluated. `Semantic.validateLibrary` and `validateExpression` independently
check references, nominal typing, signatures, composite shapes, resolution
references, static constraints, and value recursion boundaries. Their executable
checks have explicit resource/depth limits. `CheckedLibrary.wellTyped` proves
acceptance by this stage-specific checker; it is not a proof of full VHDL legality
or of semantic preservation of analysis.

See the [conformance inventory](../../tests/VHDL2008Conformance.md) for
implementation links by clause and [rule coverage](../../tests/RuleCoverage.md) for examples. Some named aggregates and
attributes type-check without a constant value being available. The embedded
STANDARD, STD_LOGIC_1164 and NUMERIC_STD declarations supply their interfaces.
[Numeric evaluation](../../CompilationPipeline.md#bind-and-execute-numeric-operations)
uses the selected signed or unsigned type and the operands' actual widths.
REAL calculations round each typed result to binary64. Physical literals
use exact unit scales and integral primary units. Builtin integer/natural/positive use the
current fixed bounds; user numeric base types do not model implementation-specific
finite ranges. See the [numeric model](../../ImplementationNotes.md#checking-the-embedded-standard) for the built-in bounds.

## Sequential behavior and testbench analysis

`Semantic.Behavior.analyzeFiles : List SourceFile → Result CheckedProgram`
performs declaration analysis and checks every process and subprogram statement
body. `Behavior.analyzeLibrary` reuses an already typed library. The result owns
an updated declaration library plus source-level `Body`/`Statement` trees; it
requires neither a selected top nor a synthesized circuit.

```lean
open LeanVHDL.ResolvedCore
-- Semantic.Behavior.analyzeFiles files
--   : Result Semantic.Behavior.CheckedProgram
```

Supported statements include variable/signal assignments, conditional and
selected assignments, force/release, if/elsif/else, ordinary and matching case, for/while/plain
loops, labelled next/exit, return, procedure calls with named/default actuals,
wait/on/until/for, assertions, reports, and null. Discrete loop ranges can be
subtypes or constrained `'range`/`'reverse_range` attributes. Postponed process
metadata and process sensitivity are retained. Transactions retain value/null,
`after`, transport/inertial mode, and explicit rejection time; dynamic delays
remain expressions. Case analysis checks disjointness and coverage with intervals
for scalars and cardinality for constrained enumeration arrays.

The independent `Behavior.validateProgram` checks body coverage, types, writable
target classes and modes, loop ownership, return kinds, sensitivity signal names,
static delay order/rejection constraints, guarded-signal disconnection, and both
direct and transitive suspension restrictions. Pure-function analysis checks
nonconstant captures and impure calls, including effects through analyzed
procedures. Impure functions can read/write external signals. A call to an absent
procedure body does not establish that a sensitive process cannot suspend.
`CheckedProgram.wellTyped` proves acceptance by this bounded, executable checker;
it does not prove correspondence to the source or full standard conformance.

`Program.pendingConcurrent` explicitly retains concurrent regions awaiting
analysis. `Library.pendingBodies` still describes the declaration-only stage;
consult the `Program` for analyzed sequential regions. No concurrent region is
silently marked checked by the sequential pass. The next stages handle the remaining work.

| Operation | Implementation and evidence |
| --- | --- |
| Bind components, specialize generics and expand generates | [Concurrent elaboration](Semantic/Concurrent/Elaborate.lean) and [configured generic instances](../../LeanVHDLTest/Simulation/Declarations.lean) |
| Distribute assignments across composite targets | [Aggregate tests](../../LeanVHDLTest/Simulation/Aggregates.lean) and [array associations](../../LeanVHDLTest/Simulation/ArrayAssociations.lean) |
| Execute impure initializers, file operations and protected calls | [Initialization](../../LeanVHDLTest/Simulation/Initialization.lean) and [storage](../../LeanVHDLTest/Simulation/Storage.lean) |
| Schedule scalar and composite signals across instances | [Scheduler](../Simulation/Scheduler.lean) and [signal tests](../../LeanVHDLTest/Simulation/Signals.lean) |

## Representation

| File | Role |
| --- | --- |
| `Names.lean` | General declarations, regions, lexical points, imports, and overload lookup |
| `Units.lean` | Source-level library units, declaration sites, pending analysis tasks, index validation |
| `Index.lean` | Library-unit collection, dependencies, contexts, and nested declaration indexing |
| `SourceView.lean` | Shared source-tree access and diagnostics |
| `Semantic/Model.lean` | Source-level nominal types, subtypes, declarations, and typed expressions |
| `Semantic/Analyze.lean` | General declaration, subtype, profile, and expression analysis |
| `Semantic/Eval.lean` | Exact static evaluation and subtype membership checks |
| `Semantic/Validate.lean` | Independent typed-library/expression checker and `CheckedLibrary` |
| `Semantic/Behavior/Model.lean` | Typed statements, loops, suspension, transactions, and source bodies |
| `Semantic/Behavior/Analyze.lean` | Process/subprogram body analysis and procedure calls |
| `Semantic/Behavior/Validate.lean` | Body invariants, case coverage, purity/suspension effects, and `CheckedProgram` |
| [Semantic tests](../../LeanVHDLTest/ResolvedCore/Semantic.lean) | General semantic acceptance/rejection and corruption regressions |
| `Basic.lean` | Typed reference IDs, type/subtype and overload tables, typed expressions, objects, processes, drivers, instances, bindings, source locations |
| `Logic.lean` | Nine-valued scalar IEEE 1164 logic, resolution, and edge predicates |
| `Prelude.lean` | Scalar STANDARD/1164 signatures, pure primitive evaluation, exact TIME units |
| `Analyze.lean` | Library/use visibility, design-unit collection, scalar interfaces |
| `Resolve.lean` | Object lookup, contextual literal typing, overload selection, attributes, locally static evaluation |
| `Elaborate.lean` | Component/direct-entity binding, port maps, hierarchy expansion, statement resolution, driver allocation |
| `Validate.lean` | Independent executable invariant checker and `CheckedDesign` |
| `API.lean` | Checked elaboration entry points and diagnostic rendering |
| [Scalar tests](../../LeanVHDLTest/ResolvedCore/Scalar.lean) | Whole-design, accepted/rejected fixture, standard-logic, and corruption tests |

### Scalar representation

The rest of this section describes `ResolvedCore.Design`. For the hierarchy
used by timed simulation, see [`Semantic.Concurrent.Design`](Semantic/Concurrent/README.md).

A scalar `Design` owns tables of types, subtypes, subprograms, objects, instances,
processes, and drivers. Every core expression carries a base type and source
origin. Object declarations retain subtype constraints and resolution functions.
Names become typed IDs; calls identify a selected overload. Direct port-to-signal
bindings retain both the binding expression and an alias to the enclosing signal.
`canonicalObject` follows these connections to identify the enclosing net.

Statements contain signal schedules, variable writes, Boolean branches, or null.
Each process/target pair owns one driver, shared by all its assignment branches.
Waveforms preserve value expressions, exact delay expressions, transport/inertial
mode, and explicit rejection times. TIME literals normalize to integer
femtoseconds, without floating point. Finer-than-femtosecond literals are rejected;
dynamic timing expressions remain expressions and require runtime checks later.
Source delays are behavioral VHDL data, **not** assumed physical port-pair delays.

`validate` checks table references, the fixed builtin environment, expression and
statement types, ownership and scope, preorder hierarchy, bindings and aliases,
static delay ordering/rejection constraints, and multiple drivers on unresolved
canonical nets. Recursive expression/statement checks have a depth limit of 1024.
`CheckedDesign.wellFormed` proves that this checker accepted the design. It is not
a proof that elaboration implements every VHDL rule or that a circuit satisfies a
timing property. The [general simulator](../Simulation/Network.lean) resolves
contributions across port boundaries.

## Current scalar elaboration subset

Supported constructs include scalar Boolean/bit/logic/integer/TIME ports and
objects; locally static initializers/constants; scalar standard operators;
`rising_edge`, `falling_edge`, `'event`, and `'last_value`; component and direct
entity instantiation; positional/named/open/default port associations; ordinary
processes with sensitivity lists or `all`; if/elsif/else; conditional and simple
signal assignments; variable assignment; and null. Output ports can be read, as
in VHDL-2008. Signal parameters require actual signal names. Scalar IEEE semantics
include weak levels, unknowns, and the single-driver `'-'` resolution exception.
Integers are mathematical Lean integers; `natural` and `positive` use explicit
bounds through 2147483647. This is not a selectable machine-integer model.

`std.standard` and the supported scalar part of `ieee.std_logic_1164` have explicit
signatures and meanings. The small scalar elaborator recognizes the
`ieee.numeric_std` import. Use the [timed simulator](../../ImplementationNotes.md#signed-and-unsigned-arithmetic)
for numeric vectors and arithmetic.

Arrays/vectors, generics/generates, user packages/subprograms/types, configurations,
wait/loop/case statements, postponed/guarded/force/release assignments, and other
unsupported constructs produce diagnostics. Component port defaults are also
rejected; direct entity defaults are supported. The scalar elaborator currently
supports the `work` design library; the general index supports multiple logical
libraries. All scalar interfaces are analyzed; only architectures reachable from
the selected top have their bodies resolved. The frontend accepts a broader syntax
than this first semantic implementation.

## Running the checks

```sh
lake exe semantic_tests
lake exe behavior_tests
lake exe concurrent_tests
lake exe resolved_core_tests
lake exe frontend_tests
lake build
```

The [optional comparison suites](../../LeanVHDLTest/Differential/README.md) check the same
stages against GHDL.
