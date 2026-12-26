<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# The LeanVHDL compilation pipeline

LeanVHDL turns VHDL source into a checked hierarchy. A timed simulation
compiles that hierarchy into resumable processes and a signal network.
Combinational evaluation extracts an ordered netlist from the same hierarchy.
The two paths have different acceptance criteria.

**Where does a variable live?** Its name resolves to a declaration. Each
instance of its enclosing process gets a separate initial object. During
execution the current value lives in that process's local bindings. A
procedure can temporarily have a different value for a formal associated
with that variable. The [worked example](#two-workers-one-process-body)
lets you inspect all four values while two calls are suspended.

For installation
and examples see the [README](README.md). For commands, resource limits
and test procedures see [Implementation notes](ImplementationNotes.md).
For decisions where a simulator disagrees with a language rule see
[VHDL-2008 and GHDL](VHDL2008StandardVsGHDL.md).

- [Entry points and intermediate results](#entry-points-and-intermediate-results)
- [Two workers, one process body](#two-workers-one-process-body)
- [Source text and Lean quotations](#source-text-and-lean-quotations)
- [Visibility and name resolution](#visibility-and-name-resolution)
- [Typed declarations and statement bodies](#typed-declarations-and-statement-bodies)
- [Instance construction and drivers](#instance-construction-and-drivers)
- [Process compilation and storage](#process-compilation-and-storage)
- [Execution and suspension](#execution-and-suspension)
- [Signal updates and scheduling](#signal-updates-and-scheduling)
- [Traces and the Infoview](#traces-and-the-infoview)
- [Combinational evaluation](#combinational-evaluation)
- [Resolved signals and bidirectional pins](#resolved-signals-and-bidirectional-pins)
- [Inferring logic and storage](#inferring-logic-and-storage)
- [Exporting the checked network](#exporting-the-checked-network)
- [What the checks establish](#what-the-checks-establish)

## Entry points and intermediate results

```text
vhdl … where      [vhdl| … |]      #include_vhdl      SourceFile.read
      └──────────────────┬──────────────────┘                │
                      CST.Tree                               │
                         └─────────────┬─────────────────────┘
                                List SourceFile
                                       │
                    indexFiles → Units.Index
                                       │
                 Semantic.analyzeIndex → Semantic.Library
                                       │
                Behavior.analyzeLibrary → Behavior.CheckedProgram
                                       │
              Concurrent.analyzeBehavior → Concurrent.Program
                                       │
      Top + limits → Concurrent.elaborateProgram → Concurrent.CheckedDesign
                                                    │
                              ┌─────────────────────┴────────────────────┐
                         Simulation.run                         Hardware.compile (*)
                              │                                ┌─────────┴────────────┐
                    Simulation.start + step            Netlist.generateMachine   Resolved.extract
                              │                                │                      │
                       Simulation.Trace                 Netlist.Machine        Resolved.Machine
                         ┌────┴────┐
                    histories   ProofWidgets / terminal
```

Here `Behavior` and `Concurrent` are under `LeanVHDL.ResolvedCore.Semantic`.
`Netlist`, `Resolved` and `Hardware` are under `LeanVHDL.CircuitIR`.
(*) `Hardware.compile` performs elaboration internally and dispatches on the
checked design. The general hierarchy path above is
distinct from the older scalar API in [ResolvedCore](LeanVHDL/ResolvedCore/README.md).

| Starting point | Calls made | Successful result |
| --- | --- | --- |
| [`#trace_vhdl`](LeanVHDL/Widgets/Waveform.lean) | `Widgets.showDesign` → `LeanVHDL.trace` → `Simulation.runFiles` | A trace rendered in the Infoview and as a terminal table |
| [`#eval_vhdl`](LeanVHDL/Evaluate.lean) | `LeanVHDL.evaluate` → `Hardware.compile` → `Hardware.eval` | Settled output levels for one input vector |
| [`#synth_vhdl`](LeanVHDL/Evaluate.lean) | `LeanVHDL.synthesize` → `Netlist.synthesizeFiles` → `Machine.toVerilog` | A structural Verilog module in Infoview or a file |
| [`leanvhdl synth`](Main.lean) | `SourceFile.read` → `Netlist.synthesizeFiles` → `Machine.toVerilog` | The same module on standard output or in a new file |
| [`leanvhdl simulate`](Main.lean) | `SourceFile.read` → `Concurrent.analyzeFiles` → `Concurrent.elaborateProgram` → `Simulation.run` | A timed trace, optional JSON and VCD, and a process exit code |
| [`leanvhdl eval`](Main.lean) | `SourceFile.read` → `Hardware.compile` → `Hardware.eval` | Settled output levels on standard output |
| [`Concurrent.elaborateFiles`](LeanVHDL/ResolvedCore/Semantic/Concurrent/API.lean) | `analyzeFiles` → `elaborateProgram` | A checked hierarchy for inspection, simulation or extraction |

The public [Lean functions](LeanVHDL/Evaluate.lean) infer the top only when
the main tree contains exactly one entity. Both `trace` and `synthesize` prepend the trees passed
in `imports` to the main tree **after** choosing that top. A Lean `import`
makes a definition available to Lean. Passing its tree in `imports` supplies
the VHDL design units to the analyzer. A VHDL `use` clause then controls name
visibility within a design unit. The [ALU bench](LeanVHDLTest/Examples/LeanFiles/Sequential/ALU/Bench.lean)
uses all three mechanisms.

## Two workers, one process body

Put the following blocks in order in one Lean file. The two instances have
different clock histories. Both enter `increment` at 5 ns, after only instance
`a` has completed an earlier call. The wait inside the procedure makes the
difference between an input copy, a caller variable and a scheduled output
observable.

```lean
import LeanVHDL

open LeanVHDL LeanVHDL.ResolvedCore

/-- Two instances of one process body suspend inside the same procedure. -/
vhdl source where
  entity cell is
    port (
      clk : in bit;
      q : out integer := 0
    );
  end entity;

  architecture rtl of cell is
  begin
    worker : process
      variable n : integer := 0;

      procedure increment(variable x : inout integer) is
      begin
        x := x + 1;
        wait for 1 ns;
      end procedure;
    begin
      wait until rising_edge(clk);
      increment(n);
      q <= n;
    end process;
  end architecture;

  entity bench is
  end entity;

  architecture sim of bench is
    signal clk_a, clk_b : bit;
    signal qa, qb : integer := 0;
  begin
    clk_a <= '1' after 1 ns, '0' after 2 ns, '1' after 5 ns;
    clk_b <= '1' after 5 ns;
    a : entity work.cell port map (clk_a, qa);
    b : entity work.cell port map (clk_b, qb);
  end architecture;
end vhdl

#trace_vhdl source (top := "bench") (deltas := true)
```

### Predict the trace

Each row describes the state **after** the processes have run in that
cycle. A dash means that the procedure has no active call. The output
columns are the effective values of the parent signals.

| Time | What just happened | a.n | a.x | b.n | b.x | qa | qb |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 ns Δ0 | Both workers reach their first clock wait | 0 | – | 0 | – | 0 | 0 |
| 1 ns Δ0 | A copies 0 into x, increments x and suspends | 0 | 1 | 0 | – | 0 | 0 |
| 2 ns Δ0 | A returns, copies x into n and schedules q | 1 | – | 0 | – | 0 | 0 |
| 2 ns Δ1 | The scheduled value propagates through the output port | 1 | – | 0 | – | 1 | 0 |
| 5 ns Δ0 | A and B both increment their own x and suspend | 1 | 2 | 0 | 1 | 1 | 0 |
| 6 ns Δ0 | Both procedures return and both workers schedule q | 2 | – | 1 | – | 1 | 0 |
| 6 ns Δ1 | Both outputs become visible in the same update | 2 | – | 1 | – | 2 | 1 |

At 2 ns the falling edge of `clk_a` coincides with the procedure timeout.
The active wait at that instant is `wait for 1 ns`. After returning, the
worker reaches the end of its process and restarts at the clock wait. It
does not consume the same clock event again.

### Inspect the suspended values

The trace contains signals. Use the intermediate simulation state to see
locals. The ten-step bound keeps this inspection finite if the example
changes. It counts calls to `step`, independently of the 5 ns target.

```lean
/-- Inspect the two suspended frames at the end of the 5 ns update. -/
def inspectWorkers : Result (List String) := do
  let files : List SourceFile := [{name := "example", tree := source}]
  let checked ← Semantic.Concurrent.elaborateFiles files {entity := "bench"}
  let design := checked.design
  let env := design.program.behavior.library.names
  let mut state ← Simulation.start checked
  let target := (Duration.of 5 .ns).timeFs
  for _ in [:10] do
    if state.trace.timeFs == target then break
    state ← Simulation.step state
  unless state.trace.timeFs == target do
    errorAt {} .executionLimit "the example did not reach 5 ns"
  let mut rows := []
  for frame in state.processes, process in design.processes do
    let .body _ := process.code | continue
    let owner := design.instances[process.owner.index]!
    for (id, operand) in frame.locals do
      let name := (← env.getDeclaration id).name.spelling
      let .number n := operand.value | continue
      rows := s!"{owner.path}  {name} = {n}  (declaration {id.index})" :: rows
  return rows.reverse

#eval show IO Unit from do
  let rows ← IO.ofExcept (inspectWorkers.mapError (fun errors => reprStr errors))
  for row in rows do IO.println row
```

Expect rows with this relationship. The numeric IDs depend on the indexed
source set, so compare them for equality within this run.

```text
bench.a.worker  x = 2  (declaration X)
bench.a.worker  n = 1  (declaration N)
bench.b.worker  x = 1  (declaration X)
bench.b.worker  n = 0  (declaration N)
```

The two occurrences of X identify the same formal declaration. The two
occurrences of N identify the same process variable declaration. X and N
differ. The two processes have separate local lists. Looking up X in one
list cannot fetch X from the other. The process and state arrays line up
because `prepareProcesses` traverses the design in process ID order.

### Which identity answers which question?

| Question | Identity or location | Example |
| --- | --- | --- |
| Where did this syntax originate? | `Origin.source` and optional `CST.Span` | Both workers point to the same declaration of `n` |
| Which declarations were visible? | `Names.Point` with `ScopeId` and an ordinal cutoff | The procedure body can see earlier process declarations |
| What does this name denote? | `DeclId` in the analyzed library | The argument of `increment(n)` refers to N |
| Which elaboration of the region is this? | `InstanceId` | `bench.a.worker` and `bench.b.worker` are distinct |
| Which object was initialized? | `ObjectId` in `Design.objects` | Two variable objects refer to N and have different owners |
| Which execution is suspended? | `ProcessId` indexing `State.processes` | Each has its own continuation and timeout |
| What is the current variable value? | `ProcessState.locals` during suspension, interpreter locals while running | At 5 ns the two bindings for N hold 1 and 0 |
| What is the current signal value? | One history slot per scalar leaf | The two `q` ports have separate effective values |
| Whose future assignment is this? | Driver table position for a process and a `SignalLeaf` | The assignment to A's `q` updates A's queue |

[Typed IDs](LeanVHDL/ResolvedCore/Basic.lean) distinguish index kinds in
Lean. They are relative to the tables in one analysis or elaboration. The
type of a `DeclId` alone cannot stop a caller from supplying an ID from a
different library. Keep the corresponding environment with its IDs.

## Source text and Lean quotations

Two operations are called elaboration in this project. **Lean elaboration**
turns a quotation into a Lean definition or term containing a concrete
syntax tree. **VHDL elaboration** later specializes a typed design for a top
entity, creates instances and allocates objects. Successfully defining
`source` tells us that the quotation parsed. A call to `trace` or
`evaluate` can still report a name, type, binding or execution error.

1. [Syntax](LeanVHDL/VHDLFrontEnd/Syntax.lean) and
   [Elab](LeanVHDL/VHDLFrontEnd/Elab.lean) handle the Lean surface forms.
   A named design block creates a definition of type `CST.Tree`.
   `#include_vhdl` emits a definition using `vhdl_file%`. Relative paths are
   resolved from the enclosing Lean file. The [file reader](LeanVHDL/VHDLFrontEnd/File.lean)
   tries UTF-8 first and falls back to Latin-1.
2. The [lexer](LeanVHDL/VHDLFrontEnd/Lexer.lean) preserves spelling, comments
   and whitespace. The [parser](LeanVHDL/VHDLFrontEnd/Parser.lean) groups tokens
   into grammar productions. A name with parentheses can still need semantic
   analysis to distinguish an indexed object from a function call.
3. [`CST.Span`](LeanVHDL/VHDLFrontEnd/CST.lean) is a half-open interval of
   zero-based UTF-8 byte offsets in the decoded source. Leading trivia belongs
   to the token but falls outside its span. EOF owns trailing trivia.
   `Origin.source` selects a source file by its position in the analysis
   input. Preserve that order when formatting diagnostics.
4. `elaborateSource` checks that reconstructing the tree gives the original
   text. It emits constructors directly for quotations with at most
   4,096 UTF-8 bytes and 128 tokens, including EOF. Both thresholds affect
   storage only. Larger inputs remain valid. The [FIFO example](LeanVHDLTest/Examples/LeanFiles/AsyncFIFO/Design.lean)
   exceeds the token threshold. Embedding the individual constructors
   for this design exceeded Lean's recursion limit. When
   either threshold is exceeded, [`CST.Packed`](LeanVHDL/VHDLFrontEnd/Packed.lean)
   must decode to the original tree, including tokens and spans, before
   embedding. Neither representation reparses the source at runtime.
5. The CLI uses [`SourceFile.read`](LeanVHDL/ResolvedCore/Source.lean) to
   decode and parse designs at run time. Both paths now have a tree, a source
   name and a logical library, which defaults to `work`.

The timed CLI calls the same stages as `Simulation.runFiles` separately
so it can identify a failure during analysis, elaboration or execution.
The CLI records the current `--work` library alongside each path before
reading the sources. A qualified top selects its own library. An unqualified
top inherits the last file’s library. The same selection supplies the generic
map and the elaboration root for simulation and synthesis. Each source’s
`work` alias is bound separately by the unit indexer.
File order assigns source indices
and determines which declarations are visible to later units. The same
checked hierarchy supplies the scheduler with objects, processes and drivers.
Only [the executable](Main.lean) converts a completed trace into a
[shell status](ImplementationNotes.md#simulation-exit-codes). A failed
assertion can end a run with a usable trace. A compiler diagnostic or
exhausted execution budget returns an error before export.

For named blocks and includes, Lean records the source location after the
definition is accepted. Source metadata is used for navigation. Simulation
can still run on a computed tree with no editor location.

### Where to find a grammar rule

[`Parser.lean`](LeanVHDL/VHDLFrontEnd/Parser.lean) selects the entry point
and checks for trailing input. The rules in [`Parser/`](LeanVHDL/VHDLFrontEnd/Parser)
share a token cursor and build the same concrete tree for files and quotations.

| Module | Responsibility |
| --- | --- |
| [Basic](LeanVHDL/VHDLFrontEnd/Parser/Basic.lean) | Read tokens, report errors and group children into tree nodes. |
| [Expressions](LeanVHDL/VHDLFrontEnd/Parser/Expressions.lean) | Parse names, associations, operator precedence, ranges and subtype indications. |
| [Interfaces](LeanVHDL/VHDLFrontEnd/Parser/Interfaces.lean) | Parse generic and port clauses, parameters, maps and components. |
| [Specifications](LeanVHDL/VHDLFrontEnd/Parser/Specifications.lean) | Parse context items, attributes, groups, disconnection specifications and configuration bindings. |
| [Declarations](LeanVHDL/VHDLFrontEnd/Parser/Declarations.lean) | Parse declarative parts, including nested types, subprograms and packages. |
| [Statements](LeanVHDL/VHDLFrontEnd/Parser/Statements.lean) | Share assignment, assertion, call and branch syntax across sequential and concurrent regions. |
| [Sequential](LeanVHDL/VHDLFrontEnd/Parser/Sequential.lean) | Parse individual statements and statement lists in processes and subprograms. |
| [Concurrent](LeanVHDL/VHDLFrontEnd/Parser/Concurrent.lean) | Parse processes, blocks, instantiations and generate statements. |
| [DesignUnits](LeanVHDL/VHDLFrontEnd/Parser/DesignUnits.lean) | Pair each context clause with its library unit and assemble a design file. |

For example, the sequential and concurrent parsers both use the same
rule for `if`. The sequential parser supplies a statement list after
`then`. The concurrent parser supplies a generate body after `generate`,
which can introduce local declarations. This keeps the grammar for nested
branches in one place without a circular import.

### What a successful parse establishes

The frontend retains the complete source, including comments and whitespace.
The [upstream scan](LeanVHDLTest/Differential/Upstream/README.md) reconstructs
each successfully parsed file and checks that text against the decoded input.
For example, the parser recognizes protected bodies, external names,
type and subprogram generics and aggregate targets. Later passes can
still reject a feature. The indexer checks generic bindings before specialization.
An aggregate target proceeds to statement analysis, which needs the
type of the source and the declaration of every destination.

### Tool directives and protected input

The [lexer](LeanVHDL/VHDLFrontEnd/Lexer.lean) reads a tool directive where
a separator is allowed. It retains the full line as trivia. A separate
`scanDirectives` call returns the original spelling, arguments and byte
span of each vendor instruction. Quoted text and comments cannot start
a directive. A vendor instruction has no simulation effect.

An author's `protect begin` and `protect end` delimit plaintext. A normal
quotation still contains that plaintext. To exchange the design, use the
[author API](LeanVHDL/VHDLFrontEnd/Protect/Author.lean) **before** embedding
it. This step hands the body and its specifications to a trusted service,
checks the requested recipients and methods, renders the encoded blocks and
parses the result again. It copies source outside each envelope unchanged.

The ordinary parser stops at `begin_protected`. Treating the payload as
trivia could produce a successful simulation with part of a circuit missing.
The [protected runner](LeanVHDL/Simulation/Protected.lean) processes the
envelope separately. It validates metadata and byte counts, checks licenses,
asks the host for verified plaintext and inspects nested directives before
analysis. Each expanded envelope retains a byte range in the resulting file.
The [viewport check](LeanVHDL/Simulation/Viewport.lean) resolves each qualified
name against declarations in that range. The result pairs a declaration ID
with the granting interval and its access mode. Before requesting runtime
licenses the checker visits typed expressions, statements and port maps.
A read on the right of an assignment is checked separately from the update
to the target. Array indices on the target side are reads too.

An external name can refer to a different object in each instance.
The checker finds possible targets with the same final identifier. For
each candidate it applies the object's permissions to the proxy for that
external name. An illegal operation puts the pair of declaration IDs in
`deniedBindings`. When [binding the reference](LeanVHDL/ResolvedCore/Semantic/Concurrent/External.lean),
the elaborator checks the proxy and the actual target together, before
the reference is available to an initializer or statement. This permits
a read of a child’s signal even if a signal in the parent with the same
name is write-only.

For protected runs, hierarchical path attributes return a single colon.
The runner returns only a completion category. Its internal trees and trace are
unavailable to quotation expansion, waveform export and synthesis. See the
[host requirements](ImplementationNotes.md#protected-designs) for limitations.

### Following a name in VS Code

The [editor integration](LeanVHDL/Editor/Integration.lean) runs the ordinary
Lean elaborator first. It reads comment trivia from the same source and
publishes the [primary units](LeanVHDL/Editor/Catalog.lean) of each named
block in the Lean environment. An extracted unit has its own byte offsets.
Adding the start of that unit back to the quotation offset gives the original
Lean file position. Lean converts this position to the UTF-16 range sent to
the editor. Imported interfaces carry their module names and declaration
ranges in compiled Lean modules.

During interactive elaboration, [reference lookup](LeanVHDL/Editor/References.lean)
indexes the active quotation and its uniquely identified dependencies.
It uses the compiler's declaration sites for initializers, statement scopes
for processes and member scopes for named associations. Calls that need
overload resolution and record selections use the typed analyzer. A failed
lookup cannot select a declaration by spelling alone. The declaration itself
can still show documentation when indexing fails. The editor adds no design
inputs to evaluation, simulation or synthesis.

## Visibility and name resolution

### Build the index before allocating instances

[`indexFiles`](LeanVHDL/ResolvedCore/Index.lean) builds a
[`Units.Index`](LeanVHDL/ResolvedCore/Units.lean). It registers logical
libraries and collects primary headers before secondary headers. It then
visits unit dependencies, recording prerequisites before dependents and
reporting a cycle if a unit is revisited on the active dependency stack.
The index keeps the source trees for later passes.

Before allocating declaration IDs, `activeUnits` scans source versions
from last to first. The key includes the logical library, unit kind,
designator and, for a secondary unit, its primary name. It restores the
surviving versions to input order. Two entities can therefore both have
an architecture called `rtl`. A later `rtl` for one entity leaves the
other untouched. Each batch builds fresh declarations and reanalyzes
dependents. Source numbers and byte offsets still refer to the original
files. Discarded versions do not supply bindings.

A secondary unit's context is nested under the primary unit's scope.
This is how an architecture can refer to its entity's ports and a package
body can refer to the public declarations. Each unit also has its own
context for library bindings, imports and the implicit standard environment.
The index represents one batch of files. Within a single design file,
`checkUnitOrder` compares each dependency's source span with the unit that
needs it. This catches an architecture before its entity or a `use` clause
before the package in the same file. Across files the batch still uses
dependency order. Source IDs identify files for diagnostics.

Ordinary analysis appends the [STANDARD quotation](LeanVHDL/Standard/README.md)
after the input files. This keeps the original source numbers stable. If
a file mentions `TEXTIO` or `STD_LOGIC_1164`, the indexer also appends the
TEXTIO declaration. The logic package needs it for its READ and WRITE
overloads. Mentioning `STD_LOGIC_1164` adds its declaration and body in
library IEEE. A use clause or a selected name still determines visibility.
Mentioning `NUMERIC_STD` brings in that same dependency chain followed
by both numeric units. `NUMERIC_BIT` depends on TEXTIO and the predefined
`BIT` type. Each `_UNSIGNED` package adds its own numeric dependency.
The `IEEE_BIT_CONTEXT` and `IEEE_STD_CONTEXT` references add the units
needed by the corresponding quoted context. The empty VHDL-2008
`STD_LOGIC_TEXTIO` compatibility package has its own identity.
A reference to `FIXED_GENERIC_PKG` adds `FIXED_FLOAT_TYPES`, the numeric
logic dependency chain and the quoted generic declaration and body.
A reference to `FIXED_PKG` also adds the quoted default instantiation.
[STD.ENV](LeanVHDL/Standard/Declarations.lean#L27) supplies the termination
procedures and the parameterless function `RESOLUTION_LIMIT`. Its profile
initially names the base type `TIME`. Once the analyzer has resolved the
quoted `STANDARD.DELAY_LENGTH` declaration, it attaches that exact subtype
to the result. The [evaluator](LeanVHDL/Standard/Operations.lean#L226)
uses the scheduler's one-femtosecond resolution.

For a custom set of packages, `indexStandardFiles` takes the quoted STANDARD
declaration in STD and any other required packages explicitly. Both paths feed
[`Semantic.Concurrent.elaborateIndex`](LeanVHDL/ResolvedCore/Semantic/Concurrent/API.lean).
It passes the chosen index through declaration analysis, behavioral analysis
and concurrent analysis before instantiating the top. It never reindexes the
design with a different set of packages.

The [catalog test](LeanVHDLTest/Standard/Index.lean) checks that all 29
units index successfully. Passing that entire index to semantic analysis
currently stops at a pending generic package specialization.

### Specialize a generic declaration

The [operator example](LeanVHDLTest/Examples/LeanFiles/GenericOperator/Bench.lean)
declares `operators` once. Its two instances give `apply` different
parameter types and different meanings for `combine`.

| Instance | Type `t` | Constant `k` | Selected overload | Example |
| --- | --- | --- | --- | --- |
| `add_three` | `integer` | `3` | `"+"(integer, integer) return integer` | `apply(4)` gives `7` |
| `toggle` | `bit` | `'1'` | `"xor"(bit, bit) return bit` | `apply('1')` gives `'0'` |

1. [Generic association](LeanVHDL/ResolvedCore/Generics.lean) expands
   grouped identifiers, assigns positional arguments in order and looks
   up named arguments by designator. An explicit `open` occupies a slot.
   A missing required actual, a duplicate or a positional argument after a
   named one fails before the compiler builds the instance.
2. [Indexing](LeanVHDL/ResolvedCore/Index.lean) follows the package name
   after `new`. Each instance gets fresh declaration IDs and a fresh member
   scope. The body gets a private child scope. The original source trees
   and spans remain available for diagnostics. Re-entering a template
   during expansion is a cycle even if the new declaration ID differs.
3. Two visibility points matter. Explicit actuals use the caller's point
   before the instance. Defaults use the point before the formal in the
   new scope, where earlier bindings are visible. A subprogram default
   written `is <>` looks up the formal designator at the caller.
4. [Declaration analysis](LeanVHDL/ResolvedCore/Semantic/Analyze.lean)
   binds `t` to the supplied subtype, checks `k` against it and resolves
   `combine` by parameter and result base types. The formal keeps its own
   spelling and refers to the selected declaration. A fresh type declared
   *inside* the template has a different identity in every instance.
   A [nested package body](LeanVHDL/ResolvedCore/Index.lean#L861)
   can occur inside the body of the enclosing package. Its lexical parent
   supplies private declarations visible at that point. A separate
   [link to the specification](LeanVHDL/ResolvedCore/Units.lean) keeps
   public members and subprogram completions tied to the correct
   instance. The [example](LeanVHDLTest/Simulation/Declarations.lean#L270)
   constructs a two-bit and a five-bit result. The private mask is visible
   inside each nested body and inaccessible from the testbench.
   When the inner package is [itself generic](LeanVHDLTest/Simulation/Declarations.lean#L310),
   each specialization gets a fresh specification. Its body sees those
   new members and the enclosing declarations visible at the original
   body's location. The scope's `parentLimit` excludes later declarations.
   The compiler elaborates that private body with its own instance, once.
5. A formal package shares the member scope of the supplied instance.
   The compiler first checks the template identity. A boxed package map
   permits any actuals of that template. Explicit and default maps
   introduce a separate set of required bindings for comparison. A
   constant comparison uses its value. Type actuals must have the same
   base and matching bounds, including directions. A subprogram or
   package actual must denote the same declaration. Comparisons requiring
   evaluated expressions or bounds stay attached to the caller's region
   until elaboration, when enclosing generic values are available.
6. A direct entity instance with a type, subprogram or package generic
   gets private entity and architecture declarations. A component instance
   also gets a private interface. The original component ID selects
   configuration rules. The specialized interface supplies the names for
   binding maps. With no explicit map, each entity generic looks up its
   corresponding component generic by name. The component and its bound
   entity remain separate hierarchy nodes. The index prepares
   [separate candidates](LeanVHDL/ResolvedCore/Index.lean#L1110) for
   configuration bindings. During [elaboration](LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L662),
   the selected rule chooses the candidate at its source site. In the
   [rebinding test](LeanVHDLTest/Simulation/Declarations.lean#L88) only
   instance `v` changes entity. The sibling keeps its default binding.
7. For `#trace_vhdl` and `simulate`, a top-level association list goes
   through the VHDL parser. Its caller is a child of the entity context
   scope. It can see imported names and cannot see declarations from the
   architecture. The original input source numbers stay fixed. A top
   requiring nonobject generics needs these bindings before port analysis.

#### How the instance gets its bounds

In `generic map (item => bit_vector(width downto 1))` the parser sees
a name followed by parentheses. Only the declaration of `item` tells us
whether the name supplies a type or a value. The
[generic map parser](LeanVHDL/VHDLFrontEnd/Parser/Interfaces.lean)
keeps the name, its arguments and their source spans. An explicit scalar
range such as `integer range 2 to 7` already has unambiguous syntax.

Once `item` is known to be a type, the
[subtype resolver](LeanVHDL/ResolvedCore/Semantic/Analyze.lean) reads
that tree at the caller’s visibility point. This is where it finds
`width`. The instance receives the original base type with its own
constraint. Reducing the name to a flat token list used to lose the
index range. That left a FIFO with an unconstrained element type.

The [generic tests](LeanVHDLTest/Simulation/GenericTypes.lean) use the
same package twice, with ranges `4 downto 1` and `3 to 5`, and inspect
the actual indices. A nested procedure writes a variable in a generic
function, then the caller checks the bounds on the returned vector.
The [CLI test](LeanVHDLTest/Simulation/CommandLine.lean) passes a range
to the top entity and verifies that an out-of-range seed fails.

### Check the template before selecting an instance

The indexer gives each interface type its own nominal identity. It makes
equality and inequality available on that type. A function returning `t`
cannot return the integer literal `3` just because every current caller
binds `t` to `integer`. The [unused template tests](LeanVHDLTest/Simulation/Subprograms.lean)
check this rule without instantiating the declaration.

For `function plus is new pick [integer return integer] generic map (3)`,
the signature selects a template by parameter and result base types.
The map then supplies the value `3` to that declaration. When the signature
mentions `ident.t`, lookup takes place in the candidate's interface. A
recursive reference in the copied body resolves to the instance. A
generic specification completed in a package body keeps the public
declaration as the name for instantiation and the private scope for
references in the body.

The [tests](LeanVHDLTest/Simulation/Generics.lean) also cover deferred
constants. A package body may compute a public value from a private
constant. The full declaration must repeat the public subtype indication.
Finding the completion during analysis does not make its value available
to earlier initializers. The interface-default exception is checked at
the default's visibility point.

### Resolve a call followed by indexing

For a function `make(n : integer := 9) return pair`, `make(2)` can
supply an argument or index the result of `make` with its default. In
`k := make(2)(1)`, the second selection requires the first result to be
an array. In `k := make(2)`, the integer type of `k` selects the indexed
interpretation. The analyzer restores the same state before each attempt,
checks all trailing selections and the expected type, then retains just
the unique successful state. The `chained` bench checks both statements.

### Carry bounds through composite values

Consider `type words is array (natural range <>) of bit_vector`. A declaration
of `words(0 to 1)(7 downto 0)` fixes two independent ranges. Selecting
`rom(1)` consumes the first and leaves the second. The expression
`rom(1)(rom(1)'left)` must read bit 7, even inside a function whose
parameter is declared simply as `words`.

1. [Analysis](LeanVHDL/ResolvedCore/Semantic/Analyze.lean) checks the nominal
   type and the constraints separately. A signal or variable needs bounds
   for every component. A constant can obtain missing bounds from its
   initializer. A designated object obtains its own bounds at allocation.
2. [Elaboration](LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean)
   records one child subtype for an array and one per field for a record.
   A matrix has multiple index ranges and a single element subtype. Its
   row associations do not introduce another dimension. A call frame
   binds the original parameter declaration before initializing locals.
   During a speculative bounds query only the fuel cost survives. Reports,
   heap updates and file operations belong to the actual evaluation.
3. [Constraint binding](LeanVHDL/ResolvedCore/Semantic/Concurrent/Constraints.lean)
   fills each open range from the corresponding component. Declared ranges,
   including null ranges, retain their labels and direction. The destination
   keeps its type identity, resolution function and scalar restrictions.
   Equal total element counts are insufficient for a matrix. A `2 × 3`
   field cannot receive a `3 × 2` value.
4. The [process interpreter](LeanVHDL/Simulation/Process.lean) keeps a
   value and its ranges together in an `Operand`. A field selection takes
   the matching child, an index takes the element subtype and a slice
   replaces just the outer range. A procedure's [saved destination](LeanVHDL/Simulation/Bindings.lean)
   includes the selected subtype and the path back to the variable.
   In `flip(buf(next_index))` the index function runs once. The input
   and copy-back use that path even if the procedure waits. Copy-back
   updates the latest enclosing value so adjacent changes survive.

The [composite bounds tests](LeanVHDLTest/Simulation/CompositeBounds.lean)
check both evaluators. They use nonzero, descending and changing ranges
because two words with different index labels can compare equal.

### Associate individual parameters

An association such as `m(1, 2) => v(2, 1)` has two different environments.
The path on the left identifies a part of `m` in the formal interface.
The right side selects an object belonging to the caller. The resolver
groups paths by their common prefixes, then checks each field or array
dimension against the formal subtype. A shifted set of indices fails
even when the two arrays have equal lengths. Each scalar position must
occur exactly once. Associations for a formal must be contiguous.

In `adjust(p.y => a, p.x => b)`, field `x` reads `b` if `x` is declared
first. The saved writer also updates `b`. For `m(1)(2)`, the outer value
contains arrays. For `m(1, 2)`, one flat list holds the matrix in row
order. [Distribution](LeanVHDL/ResolvedCore/Semantic/Concurrent/Selections.lean) preserves
that distinction when splitting a returned composite into leaf values.

Signal parameters use [views](LeanVHDL/ResolvedCore/Semantic/Concurrent/Signals.lean)
over the caller's scalar leaves. Driver discovery and the interpreter
construct the view in the same formal order. Delayed assignments retain
the identity of those leaves after return.

An output conversion such as `scale(x) => integer(value)` has two
directions. The caller evaluates `integer(value)` for an `inout` formal.
The return continuation retains the caller's destination and the selected
outward function. After any waits, it runs `scale` on the final `x` and
checks the result against the destination's subtype. Signal parameters
cannot have these conversions.

### Bind IEEE logic to the quoted package

1. [Indexing](LeanVHDL/ResolvedCore/Index.lean) gives each public declaration
   its own ID, scope and span. The package body links to its primary unit.
   We retain the complete syntax tree for this particular body and give it
   to a dedicated compiler. Ordinary package bodies still go through the
   general indexer for nested scopes.
2. [Bootstrap](LeanVHDL/Standard/Bootstrap.lean) reserves the two nominal
   type IDs used by the evaluator for `STD_ULOGIC` and `STD_ULOGIC_VECTOR`.
   Declaration analysis fills these slots from the source. It resolves
   `STD_LOGIC` as a subtype of `STD_ULOGIC` and reads `(resolved)` on
   `STD_LOGIC_VECTOR` as a resolution indication for each element. The
   resolved and unresolved forms therefore share overloads. They differ
   when a signal acquires drivers.
3. [LogicTables](LeanVHDL/Standard/LogicTables.lean) matches 79 public
   subprogram profiles to their completions and checks the names of the
   three private I/O helpers. It checks the enumeration order and dimensions
   of eight positional tables. It extracts the resolution seed, the table,
   initial value and final negation for each reduction, and the two levels
   tested by each edge predicate. A failed check rejects the Lean build.
4. The analyzer enables specialized execution only for the checked-in
   declaration and body in IEEE. A selected declaration must belong to the
   linked package scope and have a supported profile. The evaluator uses
   [Lean routines](LeanVHDL/Standard/LogicOperations.lean) for vector traversal,
   shifts, rotations, conversions and formatting. The simulator supplies
   signal history and line buffers. These routines implement the remaining
   body algorithms directly. The profile checks do not type-check every
   private statement or prove equivalence to the VHDL implementation.

### Bind and execute numeric operations

The [numeric interface](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean)
declares two array types with the same element type, `STD_ULOGIC`.
`UNRESOLVED_SIGNED` and `UNRESOLVED_UNSIGNED` have distinct nominal IDs.
`SIGNED` and `UNSIGNED` select the IEEE resolver per element. A cast between
closely related logic arrays retains the element order. The target type
determines how the next arithmetic operation interprets the bits.

[NUMERIC_BIT](LeanVHDL/Standard/VHDL2008/IEEE/NumericBit.lean) adds two
more array types. They use `BIT` and have no resolution function. The
bootstrap reserves separate identities for all four types. An assignment
between families needs an explicit element conversion. Equal widths and
the spelling `UNSIGNED` cannot establish type compatibility.

The analyzer uses the package's six explicit comparison operators in
place of the implicit comparisons for these two array types. Otherwise
equality would have duplicate profiles and ordinary array ordering would
ignore sign extension. Before evaluation, `resolveActuals` maps each named
association to its formal position and checks its subtype. The
[named-argument probes](VHDL2008StandardVsGHDL.md#named-associations-in-signed-conversions)
exercise that ordering with static and dynamic arguments.

[NumericPackage](LeanVHDL/Standard/NumericPackage.lean) pairs the 250 public
`NUMERIC_STD` subprogram profiles and the 236 `NUMERIC_BIT` profiles
with their respective completions, checks the lists of private
helpers and extracts the `STD_MATCH` table. The library validator checks
the body link, declaration scope and supported function signatures.
[NumericStd](LeanVHDL/Standard/NumericStd.lean) implements the algorithms in
Lean. This specialized path does not interpret the private VHDL statements.
A declaration in a user library with the same spelling cannot acquire
these operations. The index checks the original quoted units and the
body's link to its primary declaration.

A `BIT` enumeration uses positions 0 and 1. The same positions in
`STD_ULOGIC` denote `U` and `X`. The evaluator maps binary elements to the
logic positions for `0` and `1` at entry and requires binary elements on
return. It leaves integer parameters unchanged. Matching relations on
`BIT` call the ordinary numeric comparison and return a `BIT`. This matters
when an integer operand requires more bits than the vector.

The [BIT_VECTOR](LeanVHDL/Standard/VHDL2008/IEEE/NumericBitUnsigned.lean)
and [STD_ULOGIC_VECTOR](LeanVHDL/Standard/VHDL2008/IEEE/NumericStdUnsigned.lean)
packages take the ordinary VHDL subprogram path. For example, with
`NUMERIC_BIT_UNSIGNED` visible, the explicit `=` on `BIT_VECTOR` hides
the use-visible implicit homograph under [§12.4(b)](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=205).
The wrapper converts both vectors to `NUMERIC_BIT.UNSIGNED` and calls
the numeric comparison. Thus `"0101"` and `"101"` compare equal. Without
the import the predefined array comparison sees unequal lengths.

Three execution paths call the same evaluator. Constant folding uses values
available during analysis. Elaboration supplies generic values, actual
index ranges and bounds for open constants. The process compiler reads
signals from the current snapshot and variables from the current activation.
The leftmost bit has the greatest weight in either array direction.
`FIND_LEFTMOST` and `FIND_RIGHTMOST` translate storage positions back to
the declared indices. In a wrapper, an unconstrained formal inherits
the actual range from its call frame. The type conversion can change
the array's type while preserving that range. Searching `"1101"` at
`7 downto 4` for the leftmost one returns 7. A new arithmetic value
of the same width would start at 3. For arithmetic results the usual bounds are
`length - 1 downto 0`. The null result uses `0 downto 1`.

The evaluator converts binary operands to exact Lean integers and encodes
the result at the package-defined width before assignment. Structural
operations such as `RESIZE` preserve individual logic levels. A numeric
operation that issues a diagnostic returns it with its value. During
simulation the process records the message and checks the severity limit
before using that value. If the run continues after division by zero,
[NUMERIC_STD](LeanVHDL/Standard/VHDL2008/IEEE/NumericStd.lean#L1887)
supplies unknown bits and
[NUMERIC_BIT](LeanVHDL/Standard/VHDL2008/IEEE/NumericBit.lean)
supplies zero bits. Both traces retain the error.

### Evaluate fixed-point expressions

1. [Index](LeanVHDL/ResolvedCore/Index.lean) identifies the embedded
   `IEEE.FIXED_GENERIC_PKG` declaration and its body by source identity.
   The compiler uses the public declaration for overload resolution.
   The private implementation imports `MATH_REAL`. The native implementation
   supplies those bodies directly. This exception only applies to the
   embedded pair. A user package of the same name receives ordinary analysis.
   [The profile check](LeanVHDL/Standard/Fixed/Core.lean) pairs the 394
   public subprograms with their completions and checks the remaining
   private helpers separately.
2. [Bootstrap](LeanVHDL/Standard/Bootstrap.lean) follows the package
   specialization links and records the member scopes in `fixedScopes`.
   Each specialization owns its two array declarations and four generic
   constants. A call gets its signedness from the nominal type and its
   default rounding, overflow, guard count and warning policy from the
   selected instance. The identically spelled types of two instances
   cannot silently mix. The explicit `TO_STRING` hides the implicit
   array homograph, including in a selected name.
3. [Instance evaluation](LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean)
   and [process evaluation](LeanVHDL/Simulation/Process.lean) pass each
   value and its actual indices to the same [evaluator](LeanVHDL/Standard/Fixed/Operations.lean).
   An unconstrained formal obtains its bounds from its actual. Each nested
   result carries its own indices to the next call. Folding a bare list of
   bits at analysis time would lose the exponent. The analyzer can still
   evaluate scalar high and low queries for static subtype bounds.
   The [range queries](LeanVHDL/Standard/Fixed/Conversions.lean) interpret
   both width arguments according to the called function. `SFIX_HIGH`
   and `SFIX_LOW` exclude the sign bit. The corresponding `UFIX` queries
   and both `TO_SFIX` and `TO_UFIX` conversions use the total width.
4. [Arithmetic](LeanVHDL/Standard/Fixed/Arithmetic.lean) decodes a binary
   array as an integer coefficient multiplied by `2^low`. Addition and
   subtraction align at the smaller low index and reserve a carry above
   the larger high index. A product has high index `h₁ + h₂ + 1` and low
   index `l₁ + l₂`. The signed quotient spans `h₁ − l₂ + 1` down to
   `l₁ − h₂`. The unsigned quotient spans `h₁ − l₂` down to `l₁ − h₂ − 1`.
   `rem` takes the dividend sign. A nonzero `mod` takes the divisor sign.
5. [Conversion](LeanVHDL/Standard/Fixed/Conversions.lean) uses exact
   rational arithmetic. REAL conversion and division first discard bits
   beyond the guard field toward zero. At the destination precision,
   truncation drops low bits of the two's-complement word. Nearest-even
   rounding increments above a half or at a half with an odd retained
   coefficient. For example, with quantum ¼ and one guard bit, 9/64
   first becomes ⅛ and then rounds to zero. Applying nearest rounding
   directly to 9/64 would give ¼. Overflow may occur on this increment.
   Saturation clamps the result and wrapping retains the low bits.
6. Structural operations preserve logic states. `RESIZE` reduces
   discarded bits with IEEE logic rules, so `L` and `H` can decide
   saturation. Arithmetic on an unknown operand returns an unknown
   vector of the computed width. Scalar conversion diagnostics precede
   the enclosing operation's diagnostic. The process records each at
   the call site and applies the configured severity limit.
   [Procedure execution](LeanVHDL/Simulation/Fixed.lean) captures the
   input operands before writing `ADD_CARRY` outputs or updating a line.

### Evaluate floating-point expressions

1. A reference to `FLOAT_PKG` brings in the quoted default instantiation,
   `FLOAT_GENERIC_PKG` and its fixed-point dependencies. The indexer
   verifies the embedded declaration and body identity before selecting
   native execution. [Bootstrap](LeanVHDL/Standard/Bootstrap.lean) follows
   specialization links to register the template and its instances.
   The analyzer obtains the deferred `fphdlsynth_or_real` initializer
   from the quoted body. A [build check](LeanVHDL/Standard/Floating/Core.lean)
   matches all 231 public subprogram profiles and the private completions.
2. The first seven generic constants belong to the selected instance.
   The eighth formal is a package. Its actual supplies the nominal types
   of the fixed-point conversion profiles. The ordinary resolver binds
   named arguments and defaults before dispatch. `arithmeticSettings`
   chooses the evaluator by declaration scope. A user function called
   `divide` cannot acquire a native body merely by matching the name.
3. [Instance evaluation](LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean)
   and [simulation](LeanVHDL/Simulation/Process.lean) transfer the operand
   bits and their actual indices together. A nested call supplies the
   range of its own result. Each array assignment checks lengths and
   copies elements by position. In particular, assigning the ascending
   concatenation returned by `copysign` to `float32` reindexes the bits.
   Numeric channels and VCD preserve the destination's declared range.
   For an ascending actual we keep its left index. This distinguishes a
   literal starting at `INTEGER'LOW` from an explicitly constrained ascending
   object. The package's `mine` helper reports an unbounded operand and
   supplies zero fraction bits. Adding such a literal to
   `float(3 downto -3)` yields four unknown bits with bounds `3 downto 0`.
   [The floating-point regressions](LeanVHDLTest/Standard/Floating.lean)
   check both operand orders and the subsequent TEXTIO reads. The overload
   with `GOOD` preserves the unread suffix without issuing a report.
4. For `float(e downto -f)` the bias is `2^(e-1) - 1`. The integer
   fraction field `m` and normal exponent field `k` give a magnitude
   `(2^f + m) × 2^(k − bias − f)`. Subnormal magnitudes use
   `m × 2^(1 − bias − f)`. Class and sign are recorded independently
   of the rational value so negative zero, infinities, both NaN classes
   and unknown logic survive classification. `check_error` and
   `denormalize` affect the interpretation of the exponent fields.
5. [Arithmetic](LeanVHDL/Standard/Floating/Arithmetic.lean) chooses the
   larger exponent width and larger fraction width independently.
   Addition aligns significands and combines discarded bits into the
   low guard position. Division carries the package's sticky bit into
   normalization. Remainder shifts the divisor into the dividend's
   finite register before computing the integer remainder. `mac` aligns
   the product and addend at guard precision. Unsigned subtraction in
   this register wraps before normalization. `sqrt` iterates on
   fixed-point quantities and truncates the iteration register each time.
6. [Normalization](LeanVHDL/Standard/Floating/Core.lean) locates the
   leading bit using integer logarithms and an exact comparison. It
   rounds to nearest with ties to even, toward either infinity or toward
   zero. Carry can promote a subnormal to the first normal binade.
   [Conversions](LeanVHDL/Standard/Floating/Conversions.lean) apply
   binary64 precision at this package's REAL boundary. Direct binary128
   operations retain their full fraction throughout.
7. [Procedures](LeanVHDL/Simulation/Fixed.lean) read inputs and capture
   all variable destinations before writing the fraction, exponent and
   sign of `break_number`. Its exponent is one below the usual unbiased
   exponent. `normalize` accounts for this offset and the guard count.
   TEXTIO and the string functions share a [codec](LeanVHDL/Standard/Floating/Text.lean).
   The process records each diagnostic with its original severity.
   For example, nonzero division by zero reports an error and supplies
   the signed infinity if simulation continues.

### Evaluate real and complex math

1. The [indexer](LeanVHDL/ResolvedCore/Index.lean) adds the quoted pair
   for `MATH_REAL` when either math package is referenced. The context of
   `MATH_COMPLEX` uses `WORK.MATH_REAL` in the IEEE library. This dependency
   does not import the real functions into the user's scope.
2. [Bootstrap](LeanVHDL/Standard/Bootstrap.lean) checks both source trees
   and records the public scope. The [profile check](LeanVHDL/Standard/MathReal.lean)
   pairs the 30 functions and one procedure with their completions. A user
   declaration named `sqrt` or `log` has no special treatment.
3. [Binary64](LeanVHDL/Standard/Binary64.lean) rounds typed floating-point
   results in [constant folding](LeanVHDL/ResolvedCore/Semantic/Eval.lean),
   [elaboration](LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean)
   and [simulation](LeanVHDL/Simulation/Process.lean). Each operation receives
   the already rounded values of its children. The rational representation
   stores the exact value of each binary word. The spacing is 2^(e − 52)
   at binary exponent e, with a lower limit of 2⁻¹⁰⁷⁴. Rounding a halfway
   result chooses the even significand. A carry past the last finite binade
   raises a range error. A scalar zero has no separate sign. Universal
   expressions retain rational precision until conversion. The nominal
   type check keeps integer and physical values out of this path.

   The declaration analyzer rounds the real constants to binary64 once.
   This keeps twice `MATH_PI` identical to `MATH_2_PI`, even though the
   quoted decimals differ in their last place. Otherwise reducing
   `-MATH_PI` by a full turn can cross the positive endpoint and return
   the excluded negative endpoint.
4. Static evaluation, elaboration and process execution call the same
   [real evaluator](LeanVHDL/Standard/MathReal.lean). Rounding, truncation,
   comparisons and real modulus operate on rationals. The elementary
   functions receive a binary64 argument rounded to nearest, ties to even.
   Their finite results are decoded directly from the sign, exponent and
   significand. Exact quadrant rules precede trigonometric approximation.
   An invalid domain prevents static folding. Elaboration rejects the
   invalid call. A process emits the assertion at the call site and uses
   the fallback result if the configured severity permits continuation.
5. The original [UNIFORM procedure](LeanVHDL/Standard/VHDL2008/IEEE/MathReal.lean#L1040)
   uses normal variable formals. Its two local seed copies and the output
   live in the call frame. Returning writes back to the actual variables
   selected on entry. There is no global generator state.
6. All [MATH_COMPLEX bodies](LeanVHDL/Standard/VHDL2008/IEEE/MathComplex.lean)
   use the regular subprogram compiler. The resolver distinguishes the
   predefined equality of a record from an explicit homograph. In the
   polar representation two zero magnitudes compare equal even if their
   arguments differ. Rectangular equality still compares both fields.
   In constant initializers the elaborator rebuilds each enclosing record
   after a field write and verifies that the root belongs to the call
   frame. The caller's actual and sibling fields remain unchanged.

### Preserve the selected arithmetic overload

The static evaluator, instance evaluator and process compiler pass the
resolved argument types to [`operationDomain`](LeanVHDL/Standard/Operations.lean).
Both `3` and `3.0` can be represented by the same rational. Their types
determine whether physical division truncates toward zero or rounds to
the nearest primary unit. LeanVHDL chooses ties away from zero. The same
conversion helper handles an explicit cast from REAL to INTEGER. The
target subtype is checked after conversion.

A physical literal has a separate rule. The analyzer multiplies its
unsigned coefficient by the unit scale and takes the floor before a
surrounding unary operator is evaluated. Thus `-1.75 fs` is −1 fs while
`(-1 fs) * 1.75` is −2 fs. A physical ratio returns UNIVERSAL_INTEGER.
When an integer context requires it, the analyzer inserts a conversion
around the resolved call and preserves its declared result type. This
adaptation applies only to physical division, so it cannot introduce a
second candidate for ordinary integer arithmetic.

The predefined ordering on one-dimensional arrays compares values in
left-to-right order, regardless of the index bounds. It stops at the
first different element and uses length to break ties. The IEEE signed
and unsigned overloads continue to use numeric comparison. For signed
division, the evaluator follows the [intermediate widths and narrowing
rules](VHDL2008StandardVsGHDL.md#leanvhdl-defects-corrected-during-the-audit)
before returning a vector. Converting the unbounded quotient directly
to the final width can lose the sign of a wrapped intermediate.

### Resolve minimum and maximum

Each scalar type introduces two-argument `minimum` and `maximum`.
One-dimensional arrays have two different profiles. A pair of arrays
requires discrete elements and uses the predefined lexicographic order.
A single array requires scalar elements and returns one element value.
The [index](LeanVHDL/ResolvedCore/Index.lean) records possible profiles.
The analyzer checks the actual element type and rank once they are known.

For `maximum(3, 7) = 7`, the universal integer interpretation requires no
conversion of either literal. An explicit result context can instead
select a particular integer type. The declaration selected by overload
resolution distinguishes a predefined operation from a user function or
an IEEE numeric package function.

The [comparison](LeanVHDL/Standard/Operations.lean) determines which
operand contributes the result. The process evaluator reads each argument
once and retains the selected array’s range. If the contents are equal,
`minimum` selects the right operand and `maximum` selects the left.
A null reduction takes its identity from the element subtype. For example,
an empty array of integers constrained to `9 downto 2` has minimum 9 and
maximum 2. Generic bounds are evaluated in the declaring instance.

### Bind the predefined services

The simulator recognizes `NOW` through its declaration in STD.STANDARD.
The analyzer marks it impure because successive activations can observe
different times. The compiled expression reads physical femtoseconds from
the current snapshot. A delta cycle alone cannot change that value.
A [local function named `now`](LeanVHDLTest/Standard/Bootstrap.lean) keeps
its own body and never reads the snapshot through this rule.

For TEXTIO the [analyzer](LeanVHDL/ResolvedCore/Semantic/Analyze.lean)
checks the open mode and string expression of INPUT and OUTPUT. The file
type supplies an implicit `ENDFILE` with a file parameter and BOOLEAN result.
Ordinary overload resolution handles the formal classes, aliases, named
associations and defaults. The [compiler](LeanVHDL/Simulation/TextIO/Compile.lean)
checks the package scope and source of a resolved declaration before
dispatching it to a Lean implementation. The VHDL body stays available as
source. No foreign routines are loaded.

A LINE variable contains a nullable reference to a STRING. A wait preserves
the reference and its designated bounds. A field operation that replaces
the string releases the old allocation. The same [heap](LeanVHDL/Simulation/Storage.lean)
handles user-defined access types.

[The field reader](LeanVHDL/Standard/TextFields.lean) separates the
sign, abstract literal and optional unit. Both source literals and TEXTIO
use `numericRatio?` to check digits against the base and to apply the
exponent without floating-point rounding. TIME conversion checks the
femtosecond count against the embedded range before committing a read.

READ captures its targets before updating them. The OUT formal starts at
its type's default value, with array bounds supplied by the actual. A
successful conversion consumes the parsed prefix. On failure the original
line stays available. A call with GOOD returns false. The language
leaves VALUE undefined in this case, so callers should check GOOD before
using VALUE. LeanVHDL copies out the formal default as a deterministic
[implementation choice](VHDL2008StandardVsGHDL.md#textio-and-real-arithmetic).
A call without GOOD raises a failure assertion at the call site.
Output assignments pass through the normal subtype and bounds checks.

INPUT and OUTPUT belong to the simulation. The scheduler carries the
remaining records and committed output through ordinary and postponed
processes in execution order. File operations take effect during the call.
They schedule no signal updates. A severity stop or explicit termination
preserves the records already written. Each new run starts with a fresh
cursor. [Stream tests](LeanVHDLTest/Standard/TextIO.lean) cover suspension,
empty records, failed reads, early termination and repeated runs.

### Decide which declaration a reference sees

The [name environment](LeanVHDL/ResolvedCore/Names.lean) stores declarations
and scopes in separate arrays. `Declaration.scope` is the declaring scope.
`memberScope`, when present, is a region exposed by that declaration. A
package name is declared in one region and exports members from another.

1. Form a `Designator`. Basic identifiers compare case-insensitively.
   Extended identifiers retain their spelling, including embedded dots.
   Operator symbols and character literals have their own designators.
2. Start at a `Point` containing the scope and the exclusive ordinal
   cutoff `before`. A declaration site retains its `visibleAt` point.
   During an ordinary object declaration, `Point.hidden` also records the
   designators introduced by the identifier list. Under [§§12.2–12.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=200),
   a new object hides its outer homograph before the object itself is visible.
   A local `variable seed : integer := seed + 1;` therefore cannot read an
   outer `seed`. The [scope tests](LeanVHDLTest/ResolvedCore/Semantic.lean)
   exercise both positions of `seed` in a grouped declaration. A separate
   preceding declaration can still read the outer object.
3. Collect declarations and direct bindings visible before the cutoff.
   Collect use-visible candidates separately. When walking to a parent, use
   `min point.before (scope.parentLimit.getD scope.parentBefore)`. This
   prevents a nested region from acquiring declarations added to its parent
   after it opened. A later analysis overlay can supply an earlier limit.
4. Apply hiding to homographs. A closer object can hide an outer object.
   Distinct overload profiles can remain candidates. Directly visible
   homographs take precedence over use-visible ones. Selected-name lookup
   consults the exported region. A package's own imports do not become
   exported package members merely because they are visible inside it.
5. When hiding depends on an unresolved overload profile, the analyzer
   can collect potential candidates and resolve their profiles before final
   lookup. [`applyCandidates`](LeanVHDL/ResolvedCore/Semantic/Analyze.lean)
   tries candidates from a common analysis state, taking the expected
   result type and actual parameters into account. Ambiguity is a diagnostic.

**Worked example.** The occurrence of `x` on each side of `x := x + 1`
resolves to the procedure formal. The actual `n` in `increment(n)` resolves
in the worker. Changing that formal's spelling to `n` would create a local
homograph. The two declarations would still have distinct IDs. Runtime
access uses the resolved IDs, so it never has to repeat a text lookup to
choose between the two variables.

## Typed declarations and statement bodies

### Declarations and expressions

[`Semantic.analyzeIndex`](LeanVHDL/ResolvedCore/Semantic/Analyze.lean)
validates the index, bootstraps the library, resolves declarations and
runs [`validateLibrary`](LeanVHDL/ResolvedCore/Semantic/Validate.lean).
For the embedded STANDARD, [bootstrap](LeanVHDL/Standard/Bootstrap.lean)
selects declarations through the member scope of the STD library’s STANDARD
package. For example, the `BIT` declaration gets the evaluator’s existing
`Builtin.bit` ID. Its declaration and first subtype point back to the original
source. A type called `BIT` in `WORK.STANDARD` receives a fresh ID. The
indexer adds the scalar logic operators only for `BIT` and `BOOLEAN` in
the predefined package.

An overload profile identifies a possible earlier declaration by its
parameter and result base types. Matching that profile starts a separate
[lexical conformance check](LeanVHDL/ResolvedCore/Semantic/Conformance.lean).
The check retains parameter grouping, explicit keywords, default expression
syntax and the declared result subtype. It compares unique names at the
visibility point of each declaration. In the [expanded default example](LeanVHDLTest/Simulation/LanguageCalls.lean),
a new local constant hides `count`. Writing `work.limits.count` in the
body still selects the original declaration. Repeating the simple name
would select a different constant, even if its value were also 10.
Deferred constant subtype indications use the same lexical comparison.

The statement passes work with a library whose declarations have already
been resolved. They validate each new expression and check the whole
library at pass boundaries. An isolated expression or statement query
still validates the input and output library. During declaration analysis,
a reserved identifier may describe an incomplete type. The fast path for
completed bindings is disabled there so that cycle detection still applies.

The [indexer](LeanVHDL/ResolvedCore/Index.lean) reserves candidate
operators before it knows the element subtype of a user array.
`resolveImplicit` enables predefined shifts and unary logical reductions
only for one-dimensional arrays of BIT or BOOLEAN. A reduction returns
the element base type. Matching equality accepts arrays of BIT or
STD_ULOGIC, while matching order requires scalar operands. Numeric
packages with their own overloads keep their declared profiles.

The [logic evaluator](LeanVHDL/Standard/LogicOperations.lean) compares
matching vector positions in declaration order. It combines the results
with the nine-valued AND table. A definite mismatch therefore determines
the result even if another position yields U. The numeric packages use
their own comparison rules. A runtime comparison returns any assertion
alongside its result so that the process can record it at the current
simulation instant. Constant folding declines a call with a diagnostic.

Reservation leaves type definitions pending. The analyzer binds enumeration
literals in declaration order within the owning scope, resolves array index
subtypes and evaluates physical units in sequence. Two details of the
embedded snapshot affect this order.

* Literal resolution needs the universal integer and real types while reading
  their own range declarations. The analyzer preserves their universal
  categories when it attaches the source bounds.
* The generated `TIME` range uses `fs` before the declaration of that unit.
  For this type alone, the analyzer resolves the bounds at the visibility
  point immediately after the primary unit. User-defined physical types keep
  the normal pre-declaration visibility point.

The [semantic model](LeanVHDL/ResolvedCore/Semantic/Model.lean) separates
the following information.

| Field or type | Decision it records |
| --- | --- |
| `TypeId` | Which nominal type an expression has |
| `SubtypeId` | Which constraints and resolution information apply |
| `Expr.term` | The resolved operation, reference, selection, call or other computation |
| `Expr.staticness` | Whether evaluation can depend on elaboration or live values |
| `Object.class_`, `parameterClass`, `mode` | Whether an object is a variable, signal or value parameter and where writes are permitted |
| `Callable.parameters` and `result` | Formal order, modes, defaults, parameter declarations and optional result subtype |

In `words(0 to 1)(3 downto 0)`, the first list constrains the array and
the second constrains each word. The analyzer stores the word subtype in
`Subtype.element`. For `packet(payload(3 downto 0))`, it resolves the field
in the record and the bounds in the scope of the declaration. It keeps
the fields in declaration order. [`Subtype.shape`](LeanVHDL/ResolvedCore/Semantic/Model.lean)
applies these choices during selection, aggregate analysis, value checks
and elaboration. The [regression](LeanVHDLTest/Simulation/Declarations.lean)
creates two packets with opposite payload directions. Updating the nominal
type itself would change the interpretation of the first packet.

`resolveActuals` associates positional and named arguments, fills defaults
and checks required object classes. `expectType` rejects incompatible
nominal types and statically detectable constraint violations. It can wrap a
value in `checkSubtype` for a later check. The wrapper has a consequence
for `inout` calls. Reading a constrained actual must check its value.
Writing back must still locate the underlying variable and enforce the
caller's constraint. The [counter](LeanVHDLTest/Examples/LeanFiles/Sequential/Counter.lean)
passes a variable constrained to 0 through 3 to an `integer` formal.

When an input variable is omitted or associated with `open`, the
declaration supplies the expression. Evaluate that expression as a
value, even if it is a literal. For an explicit association the caller
must still supply a variable. The [paired tests](LeanVHDLTest/Simulation/Subprograms.lean)
exercise both cases with the same default and reject defaults on outputs.

A range also supplies type context. Suppose the three enumeration types
declare `(a, b)`, `(b, c)` and `(c, d)`. Either bound of `c downto b` is
ambiguous on its own. The analyzer tries both expressions together with
each candidate type and keeps the inference state for the single common
interpretation, the second type. Two common interpretations still fail.

### Sequential bodies

[`Behavior.analyzeLibrary`](LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean)
visits regions with sequential statements. A body has a scope, an owner,
an origin and a list of typed statements. Its owner records the process's
sensitivity and postponed flag or the subprogram declaration. A loop is
part of its enclosing body and has its own scope ID for control transfers.

The [statement representation](LeanVHDL/ResolvedCore/Semantic/Behavior/Model.lean)
keeps `assignVariable` separate from `assignSignal`. The latter retains
its delay mode and waveform. A wait keeps the on-list, condition and
timeout separately. The analyzer resolves labelled `next` and `exit` to an
enclosing loop scope before execution.

[`Behavior.validateProgram`](LeanVHDL/ResolvedCore/Semantic/Behavior/Validate.lean)
checks body coverage and ownership, targets and modes, statement typing,
case choices and return types. It follows calls to check suspension in
contexts that prohibit waiting. A sensitized process cannot hide a wait in
a called procedure. A pure function cannot capture an external mutable
object through a referenced subprogram. The explicit wait in the example's
procedure is legal because the worker has no sensitivity list.

A package specification and its completing body can use different
declaration IDs. `Behavior.Program.bodyFor?` follows `completionOf` to find
the body. Purity and suspension checks, elaboration-time function calls,
driver discovery and simulation share this lookup. At a call site the
body's own formal IDs bind the parameters used by its statements. See the
[ALU package](LeanVHDLTest/Examples/LeanFiles/Sequential/ALU/Operations.lean)
for a public function that calls a private helper.

### Concurrent templates

[`Concurrent.analyzeBehavior`](LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean)
builds typed regions, instance templates, binding rules and configurations
from the pending concurrent regions. Analysis visits generate alternatives
before selection. Elaboration later chooses which alternatives to instantiate.
An invalid statement in an inactive branch can therefore fail analysis.

The result of `Concurrent.analyzeFiles` is a reusable `Concurrent.Program`.
[`elaborateProgram`](LeanVHDL/ResolvedCore/Semantic/Concurrent/API.lean)
validates it before creating the hierarchy. This is the point at which a
caller can reuse the same analysis with another `Top` or generic map.

### Conditions

A condition first resolves with `STANDARD.BOOLEAN` as its expected type.
If that interpretation fails with a type mismatch, `analyzeCondition`
restores the original inference state and resolves `??` on the entire
expression. Overload resolution sees the predefined `BIT` operator and
any visible overloads, including `STD_ULOGIC` from `STD_LOGIC_1164`.
An ambiguous Boolean interpretation remains an error. This rule applies
to conditions such as `wait until enable`. Assigning `enable` to a
Boolean variable still requires an explicit conversion when `enable`
has type `BIT`.

### Resolving a one-dimensional array association

Consider an array whose elements are two-character strings. In the
positional aggregate `("ab", "c" & "d")`, concatenation could construct
the single string `"cd"` or a sequence of two strings. The second choice
would violate the element bounds. Bounds cannot select the operator.

The analyzer tries both nominal types from the same immutable state.
Each candidate keeps its own subtype table and any pending bounds error.
If both resolve, it reports ambiguity. If just one resolves, it restores
that candidate's bindings and applies its pending check. Nested aggregates
carry the check to the outer candidate. An explicit `string'("c" & "d")`
selects the element type directly. The [paired tests](LeanVHDLTest/Simulation/Aggregates.lean)
also exercise this distinction in process variables.

### Declaration regions and array aggregates

[Declaration analysis](LeanVHDL/ResolvedCore/Semantic/Analyze.lean) checks
the owning scope of each declaration. An ordinary local variable belongs
in a process, a subprogram or a protected body. A subprogram can receive a
signal parameter, but cannot declare a local signal. Parameters have their
own declaration kind. We also reject implicit signal attributes such as
`s'stable` on signal parameters before creating a simulation dependency.

When matching a subprogram body to a declaration, the analyzer looks up
the resolved profile and then checks how the parameters were written.
For example, grouping two identifiers under a single subtype indication
has the same profile as separate parameter declarations. A body cannot
switch between the two spellings. The parser retains that distinction
even after the type checker has allocated one binding per parameter.

Parameter defaults are compared before any expression folding. A based
literal such as `16#A#` may replace decimal `10`. The expression `5 + 5`
would evaluate to the same value but changes the lexical elements. The
[semantic tests](LeanVHDLTest/ResolvedCore/Semantic.lean) check this
distinction along with parameter renaming and omitted defaults.

A body records the declaration it completes in `completionOf`.
[Concurrent analysis](LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean)
checks those IDs once all bodies in the batch are known. A body declared
in a nested region cannot complete an outer declaration with the same
name. A package specification can be analyzed alone. When the package
body is supplied, the checker requires completions for its subprograms.
The linked IEEE bodies and subprograms marked with `STANDARD.FOREIGN`
have separate implementations.

### Attribute specifications and declaration order

The index records an [`AttributeSite`](LeanVHDL/ResolvedCore/Units.lean)
for each specification. It keeps the original syntax, source ID and the
scope and ordinal at which the specification occurred. The
[analyzer](LeanVHDL/ResolvedCore/Semantic/Analyze.lean) can then check a
specification after type resolution without making later ordinary
declarations visible. A statement label belongs to the enclosing
declarative part even though it is written after `begin`.

For example, if `alias b is q` names a signal, a specification for `b`
covers `q` as well. The analyzer resolves the alias to the declaration ID,
checks the entity class and region, and checks the value against the
declared attribute subtype. It records covered targets so `others` selects
only the remainder. Neither `all` nor `others` allows another specification
of the same attribute and class in that region. The pair of declaration
IDs for the attribute and target identifies its value. A nonstatic
specification introduces a constant at its original ordinal. Elaboration
initializes it once in the owning instance, so changing a signal later
cannot retroactively change the attribute. An expression such as
`q'tags(2)` indexes the stored array.

### Groups, linkage ports and configured generics

A group template records entity classes in order. The optional final box
admits zero or more members. The group checker resolves every constituent
at the declaration point and stores its declaration ID. Attributes on a
group refer to the group declaration, independently of its members.

A linkage port can be named on the formal side of its own association and
as an actual for another linkage port. The association checker still verifies
the signal name and type. The network creates no output driver for the
association. Ordinary expressions and assignment targets reject linkage access.

Each concrete generic component has a private interface. The index prepares
the default entity and candidate entities named by separate configurations
in that architecture. Each candidate has its own entity declaration, private
architecture scopes and maps checked against the component's actual types.
Elaboration first chooses the applicable configuration rule by scope, block
and label, then uses its source site to select the corresponding candidate.
The validator checks that all candidates belong to the same component.

### Numeric type bounds and nested resolution

A numeric type definition resolves each endpoint independently. Integer
endpoints can come from two different integer types. Both must be locally
static. The new type owns the resulting range. A subtype constraint still
checks both endpoints against its parent. The distinction matters when a
named integer subtype serves as an array slice.

A resolution indication descends through the declared array and record
types. Each field entry stores its declaration ID. The driver pass groups
leaves at the nearest whole-object resolution boundary. A resolver of an
array element instead receives one source vector per element. A report in
a resolver belongs to the signal update phase. The trace uses its function
path and a null process ID, stamps the update's instant and applies the
configured severity cutoff. A resolver of a composite contributes one
set of messages regardless of its leaf count.

### External names and expanded names

An expanded name such as `bench.color` qualifies a declaration in an
enclosing region. Lookup follows member scopes, carrying each intervening
region's declaration limit. This permits naming an outer type hidden by
a process declaration without exposing a later declaration. A secondary
unit inherits the primary's library bindings. Repeating an implicit WORK
binding in the architecture would hide an entity declaration named WORK.

An external name such as `<<signal .bench.g(1).a : bit>>` crosses instance
boundaries. Analysis records the required class, subtype and pathname
alongside a typed reference in the caller's scope. [Elaboration](LeanVHDL/ResolvedCore/Semantic/Concurrent/External.lean)
starts at the root, a library package, or the enclosing concurrent region.
It matches source labels and evaluates generate indices in the caller.
It checks aliases and initializers as declarations are elaborated. Statement
references bind after expansion. A missing child, a premature reference,
a class mismatch or incompatible bounds produce a source diagnostic.

Each reference maps to the original object ID. A write through an alias
therefore uses the same signal storage and driver analysis as a direct write.
[Name attributes](LeanVHDL/ResolvedCore/Semantic/Concurrent/NameAttributes.lean)
use the declaration's owning instance and the source labels, independently
of how the waveform viewer formats internal paths.

### Bit strings and matching choices

The [bit-string decoder](LeanVHDL/ResolvedCore/Semantic/BitString.lean)
expands a token into characters and checks that any truncation is reversible.
Only then does contextual typing check the element alphabet and array bounds.
For example, the same expansion can be valid in STRING and invalid in BIT_VECTOR.
The expansion limit is 100,000 characters, including any padding.

A matching selected assignment becomes a matching case with one assignment
per alternative. A variable assignment takes effect immediately. Signal
assignments retain their waveform, rejection policy and delay. The
[choice checker](LeanVHDL/ResolvedCore/Semantic/Behavior/Matching.lean)
builds a set of accepted enumeration positions for each pattern element
using the predefined matching equality. Two patterns overlap if the sets
intersect at every position. With disjoint patterns, summing the products
of their set sizes gives the number of covered selectors. This avoids
enumerating all vectors. The runtime checks the selector once, including
the prohibition on a dash even when an `others` arm exists. Binary netlist
lowering projects these same sets onto the two hardware levels.

### Signal names, passive processes and choices

The [statement validator](LeanVHDL/ResolvedCore/Semantic/Behavior/Validate.lean)
checks static names for sensitivity lists and signal parameters. In
`wait on bus_value(i)`, a variable `i` could change which signal the name
denotes. A static constant index identifies a fixed signal. The same
predicate checks signal actuals during overload resolution and validation.

An entity process must be passive. The checker visits both arms of a
branch, loop bodies and every case alternative, including unreachable
code. It follows calls by subprogram ID and stops revisiting a procedure
already on that call path. An assignment hidden inside a procedure still
makes the calling process active. An unavailable body prevents the checker
from establishing passivity.

For a discrete `case`, the validator compares explicit choice intervals
with the locally static selector domain before accounting for `others`.
This catches an out-of-range choice even with a default alternative.
The array form requires one dimension and a character element type.

For a one-dimensional array, a positional prefix can precede a final
`others` association. Analysis checks the count and disallows mixing that
prefix with explicit index choices. [Evaluation](LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean)
starts at the declared left bound and fills the remaining positions.
Thus `('1', others => '0')` sets the sign bit of a descending signed
vector. The same code sets the first element of an ascending array.

### Array results from concatenation and shifts

For `a & b`, the [selected profile](LeanVHDL/Standard/Operations.lean)
determines which actuals supply individual elements. An element of an
array of words can itself be an array. Treating every array value as a
sequence to append would flatten those words.

[Elaboration](LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean)
and the [process evaluator](LeanVHDL/Simulation/Process.lean) share
`concatenationBounds`. A nonempty result starts at the left endpoint
of the base array type's index subtype and follows its direction.
Two null operands retain the right range. Only the element count
determines storage size. In particular, a concatenation of UFIXED
values can start at INTEGER'LEFT. Passing the range onward lets RESIZE
diagnose the unbounded value without allocating billions of elements.

A predefined shift or rotation preserves the left operand's bounds.
The process reads both actuals once and carries the original bounds
with the new contents. Negative counts reverse direction. Rotations
reduce the count modulo the length after handling the null array.

### Array slices and alias views

A range attribute in a selection has the same syntax as an expression
argument. [Name resolution](LeanVHDL/ResolvedCore/Semantic/Analyze.lean)
recognizes the outer `'range` or `'reverse_range` after establishing that
the prefix is an array. A nested range in an index expression does not make
the outer selection a slice. For an unconstrained formal the endpoints
and direction come from the actual argument at each call.

An array alias retains a name for the original object. For example, given
`a : bit_vector(3 downto 0)`, the declaration
`alias v : bit_vector(5 to 8) is a;` makes `v(5)` denote `a(3)`.
The `arrayView` term supplies the alias bounds. The index offset counts
positions from the left in both views. [Variable writes](LeanVHDL/Simulation/Bindings.lean)
follow the original frame and [signal selections](LeanVHDL/ResolvedCore/Semantic/Concurrent/Signals.lean)
retain the same scalar leaves. [Aggregate validation](LeanVHDL/ResolvedCore/Semantic/Behavior/Validate.lean)
maps static indices back to the original object before checking for
overlapping destinations. A view introduces neither a variable copy nor
a signal driver.

### Bounds during analysis and execution

A slice direction that contradicts a known prefix direction is an error
in ordinary analysis. Other checks depend on execution. For instance,
an out-of-range index in an unreachable branch never selects an element.
`Semantic.Concurrent.analyzeFilesWithBounds files true` enables the
additional [bounds checks](LeanVHDL/ResolvedCore/Semantic/Validate.lean)
used by the CLI's `--strict-bounds` mode. The validator uses the actual
array constraint for known indices, checks the endpoints of non-null
slices, compares known array lengths and checks integer exponents.
Unknown bounds still require runtime checks. The ordinary entry point
passes `false`. A [CLI regression](LeanVHDLTest/Simulation/CommandLine.lean)
runs the same dead branch under both policies.

Universal integer expressions use the range defined in the embedded
`STANDARD`. The analyzer checks the operands before it can fold a
comparison to a Boolean. If a universal interpretation fails it still
tries declared operators. When none matches, a literal overflow keeps
its source location.

For `0 to 2 ** address_bits - 1` the array declaration supplies no
expected type for the upper bound. [Operator resolution](LeanVHDL/ResolvedCore/Semantic/Analyze.lean)
keeps the base `2` universal and resolves the exponent against the
predefined `INTEGER` type. A `POSITIVE` generic has that base type. A
separately declared integer type needs a conversion or its own operator.
The [core validator](LeanVHDL/ResolvedCore/Semantic/Validate.lean) checks
the exponent type independently. The operator inherits the least static
classification of its arguments. A power with a signal exponent must be
reevaluated when that signal changes. The [regressions](LeanVHDLTest/Simulation/Powers.lean)
exercise both type resolution and the signal dependency.

## Instance construction and drivers

### Structural parents and lexical parents

[`elaborateHierarchy`](LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean)
selects an entity or configuration, chooses its architecture, specializes
generic and port bindings, allocates declared objects and expands the
active concurrent regions. Array bounds and generate iterations are now
concrete for this instance. The [design model](LeanVHDL/ResolvedCore/Semantic/Concurrent/Model.lean)
uses two parent fields because two different traversals are needed.

| Link | Used for | In the worked example |
| --- | --- | --- |
| `Instance.parent` | Hierarchy, children and instance paths | A is a child of the bench |
| `Instance.lexicalParent` | Finding an enclosing elaboration of a declaration | The worker can find A's ports. A fresh entity has no lexical parent |
| `BoundExpr.owner` | Evaluating an actual expression in its original environment | The actual `clk_a` belongs to the bench |

[`findObject`](LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean)
starts at the given owner and follows lexical parents, comparing declaration
IDs. The hierarchy parent of an entity cannot leak its private variables
into the child. `typeIdentity` similarly qualifies a locally declared type
with its defining instance where applicable. Instances of a generated
region can have distinct nominal types while references to a package type
can share an identity.

Library package signals have one allocation at the design root. A
package declared within an architecture or block has storage belonging
to that instance. Each instance records its package scopes separately
from its own executable regions. Lookup follows lexical parents first.
Across an entity boundary, the declaration ID must identify a package
object in the root. The netlist and waveforms use the same qualified
package path. Two packages can both declare `data` without sharing it.

Generic actuals and formal defaults are evaluated in different instances.
[The interface test](LeanVHDLTest/Simulation/Initialization.lean) gives
a caller a root default and two children a port default each. One child
takes its generic default, while the other receives an expression from
the caller. Each report carries the path of the evaluating instance.
A dynamic input association has its own implicit process. The elaborator's
preview of that input does not commit any reports.

A computed package constant also has a single owner. A deferred declaration
reserves the public name. Its full declaration supplies the initialization
point, after any private declarations it needs. Both IDs lead to the
same stored object. A value that can be folded without running user code
needs storage only when a capture or external name uses it. The
[package initialization test](LeanVHDLTest/Simulation/Initialization.lean)
checks both a library package and a nested package. It reads a constant
twice and checks the number and order of initialization reports.

Every explicit process becomes an instance with its own scope and objects.
The elaborator initializes its declarations once. `Object.initial` is the
starting value. The mutable binding lives in the individual process. Default
values, generic specialization and static expressions use the bounded
elaboration evaluator. A live signal read during simulation instead reads
the current activation snapshot. The resolved `STANDARD.NOW` function
returns zero during elaboration. During simulation it reads the physical
time from the snapshot. A local function named `now` keeps its own body.

### Three ways to obtain a process

| `ProcessCode` | Origin | Owner and sensitivity |
| --- | --- | --- |
| `body` | An explicit process statement | A process instance with its own scope, sensitivity and postponed flag |
| `equivalent` | A concurrent statement represented as sequential behavior | The enclosing instance with sensitivity derived from the statement |
| `association` | A port expression requiring an implicit assignment | The target environment and a separately bound caller expression |

Direct port associations connect leaves. A dynamic input expression or
an explicit `inertial` input can introduce an implicit assignment process.
For that process the right-hand side and its sensitivity use the actual's
owner, while the destination is selected in the target environment.
This distinction affects both where values come from and when they arrive.

### Allocate drivers before running any code

[`discoverDrivers`](LeanVHDL/ResolvedCore/Semantic/Concurrent/Drivers.lean)
walks potential signal targets through branches, alternatives, loops and
procedure calls. Procedure aliases are followed back to the caller. A
`SignalLeaf` combines an object with a path of element or field positions.
[Selection](LeanVHDL/ResolvedCore/Semantic/Concurrent/Signals.lean) converts
declared indices to positions, so position zero denotes the leftmost
element in either array direction.

- Multiple assignments by the same process to the same scalar leaf share
  one driver. Taking a different branch changes the transactions on it.
- Different processes assigning the same leaf contribute different drivers.
  Variables create no drivers. Calling a procedure does not create a process.
- A port can itself contribute a source to an actual. Count sources at
  each boundary, including ports whose bodies make no assignment.
  A resolved output can combine several drivers before contributing one
  source to its actual. Unresolved signals reject multiple sources.
- For `words(addr).data`, a signal-valued `addr` makes `words` the
  longest static prefix. Every scalar leaf of `words` gets a driver
  for that process. The initial address cannot narrow this set. At
  execution [`signalTarget`](LeanVHDL/Simulation/Bindings.lean) reads
  the address from the snapshot, checks each dimension and selects
  just the data field. The queued transaction keeps that destination
  if `addr` changes before delivery.
- A signal parameter of mode `out` or `inout` gives the caller drivers
  for every leaf of the actual. A constrained formal relabels the
  positions. In the [`rebase` test](LeanVHDLTest/Simulation/Signals.lean),
  formal `v(1)` in `0 to 1` selects actual `s(2)` in `3 downto 2`.
  An independent driver on `s(3)` would still conflict. Both passes
  use `Selected.parameter` to bind the same view.
- Direct port connections pair corresponding positions. A bare signal
  actual needs a static name. A dynamic input expression or explicit
  `inertial` actual gets an implicit assignment. Initialization replaces
  only the selected part with its default. For the input in `expr-port`,
  `x(0)` keeps its constant value while `x(1)` follows the indexed input.
- [Input conversions](LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean#L110)
  take the effective value during propagation. In `d => bits(flag)` the
  initial process activation already sees the converted value. In
  `d => inertial bits(flag)` it first sees the port's initial value.
  The assignment takes effect one delta later. The same applies to
  [`not flags(0)`](LeanVHDLTest/Simulation/PortBounds.lean#L387). The outer
  expression is an operator, even though its operand contains parentheses.
- [Open port bounds](LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L214)
  come from the inward function's result, the outward function's parameter,
  or a type conversion's mark. The elaborator uses the caller's instance
  to evaluate these subtypes. It fills only missing ranges in the formal.
  For a two-way port it repeats the calculation independently for each
  direction and compares the bounds and direction, including null ranges.
  A direct path uses the selected actual's bounds. A `linkage` association
  checks the profiles without installing a simulation driver.
- A converted output retains the actual's selected subtype and scalar
  leaves. Driver checking uses those same leaves. The outward pass
  reconstructs the formal value, evaluates the conversion and writes
  its result to the captured positions. An inverse conversion on an
  `inout` reads only those positions. In [convertedBit](LeanVHDLTest/Simulation/PortConversions.lean)
  the child drives bit 1. The caller remains the sole driver of bits 0 and 2.
  In [selectedOutputs](LeanVHDLTest/Simulation/PortConversions.lean#L162)
  the selected bit belongs to the **formal**. In `high(q(low)) => a`,
  [name resolution](LeanVHDL/ResolvedCore/Semantic/Analyze.lean#L2988)
  binds the first occurrence of `q` to the child port. The converter,
  index constant and actual signal use the caller's scope. The
  [elaborator](LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean#L118)
  saves each endpoint's subtype and ordered scalar positions.
  The actual's declaration identifies its owner even for a null slice.
  An empty destination adds no driver. An empty source still supplies
  a value to a conversion with a nonempty destination.
- A whole-composite resolver takes one value per source. A child can drive
  one field directly and another through a conversion. Direct and converted
  values arrive separately. [Network construction](LeanVHDL/Simulation/PortConversions.lean#L59)
  computes a permutation for each affected leaf, using child instance IDs.
  [Resolution](LeanVHDL/Simulation/Network.lean#L289) applies that permutation
  before assembling each source. The [test](LeanVHDLTest/Simulation/PortBounds.lean#L315)
  checks that the two inputs remain `00` and `11`. Checking the result of OR
  alone would miss a swap of the low bits.
- [Conversion compilation](LeanVHDL/Simulation/PortConversions.lean)
  gives each direction a separate entry. The source value is passed
  through a temporary local so a read of the formal cannot pick up the
  previous cycle's effective value. The [scheduler](LeanVHDL/Simulation/Scheduler.lean#L200)
  restores files and protected objects before the first conversion.
  The [network](LeanVHDL/Simulation/Network.lean#L202) caches each result
  for reuse during unrelated updates. A transaction with an unchanged
  source value still calls the function. The [counter test](LeanVHDLTest/Simulation/PortConversions.lean#L253)
  checks the exact call times and the activity and event attributes.
- A component's actuals undergo static checks even when the component
  remains unbound. The [elaborator](LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean)
  resolves the binding before evaluating any interface expressions.
  With an explicit `use open` or no default entity it retains a marker
  for source coverage and netlist diagnostics. The marker has no scopes,
  objects, children or process code. The simulator therefore creates no
  port, driver or implicit input assignment. If binding selects an entity
  whose architecture is missing, elaboration still fails.
- A guarded assignment has one equivalent process. An ordinary target
  needs only a conditional around the assignment. A guarded target also
  needs a false branch that disconnects the process's own drivers.
  [Guarded signals](#guarded-signals) describes how those branches work.

[`checkDesign`](LeanVHDL/ResolvedCore/Semantic/Concurrent/Validate.lean)
checks the assembled hierarchy before either execution path receives it.
Among other checks it verifies parent and member relationships, owner
scopes, instance-qualified types, initial values, connection validity,
process origins and sensitivity. It recomputes the driver set and checks
source conflicts. Recomputing with the same discovery algorithm can catch
a corrupted table. A systematic bug in that algorithm could survive both
passes, which is why the independent behavioral tests matter.

## Process compilation and storage

[`Simulation.start`](LeanVHDL/Simulation/Scheduler.lean) takes the checked
design through two preparation passes. The first assigns signal slots and
routes. The second can then turn signal references in any process into
reads of those slots. Both passes can reject constructs outside the
executable subset.

### Storage layout

[`prepareNetwork`](LeanVHDL/Simulation/Network.lean) visits objects in design
order. Each scalar leaf has a history slot. `Kernel.slot` looks up
the object ID and the entire ordinal path. A record field contributes
its declaration position. An array contributes one position per
dimension. Position zero is always the left endpoint. Adjacent entries
in `Kernel.offsets` delimit an object's storage. A null array consumes
zero slots, so the next object can have the same starting offset.

[`flattenValue` and `rebuildValue`](LeanVHDL/ResolvedCore/Semantic/Concurrent/Signals.lean)
translate between scalar streams and structured values at the network
boundary. A matrix uses one array element per index tuple. An array of
records uses one record per outer position. `Observation.shape` supplies
the selected subtype on a read, including for `'last_value`. A delayed
vector or record uses the same layout as the original. Its
[observation](LeanVHDL/Simulation/Basic.lean) pairs those slot numbers
with the selected subtype. The registry gives each delayed signal one
transport queue and a separate starting offset in the history. An empty
array uses zero slots, so a queue number cannot identify a history slot.

[Signal binding](LeanVHDL/Simulation/Bindings.lean) registers the prefix
before any nested attribute. For `x'delayed(1 ns)(4)` it registers the whole
copy, then selects the slot for bit 4. For `x(4)'delayed(1 ns)` it selects
the source bit first. Only the first expression sees activity on bit 4
when a different bit changes. Both see an event only if bit 4 changes.
The [delivery step](LeanVHDL/Simulation/Implicit.lean) records all scalar
updates before the next process can read the snapshot.

A [signal input parameter](LeanVHDL/Simulation/Subprogram.lean) shares
those same slots across calls. An open parameter inherits the actual
bounds. A constrained parameter uses its own range after checking
dimensions. For example, the last bit of `5 downto 4` becomes index 8
inside `7 to 8`. Suspending the procedure preserves this mapping.

[Network preparation](LeanVHDL/Simulation/Network.lean) binds each leaf
to the resolver declaration stored in its subtype. At propagation time
the resolver receives the current driver contributions and connected outputs.
An unresolved leaf accepts one source. The IEEE resolver returns a single
value unchanged, even `'-'`, and folds multiple contributions from `'Z'`.
A user resolver runs through the bounded pure function evaluator even for
one source. Its unconstrained array formal gets bounds derived from the
index subtype and source count. The callee keeps these bounds alongside
its own parameter bindings so `drivers'range` has the right limits and
direction. The result must satisfy the target subtype.

When one function resolves an entire composite, its argument contains
one complete value per source. [Driver validation](LeanVHDL/ResolvedCore/Semantic/Concurrent/Drivers.lean)
groups the leaves by object, resolved ancestor and source identity.
A process or a child instance must contribute all the scalar leaves
exactly once. A resolver on just one field imposes no such requirement
on siblings. A whole-object function takes precedence over any nested
resolvers.

The outward pass walks slots in reverse. The final leaf of each group
stores its width, subtype and resolver. When the pass reaches that leaf,
`resolveGroup` collects the current inputs in the same process and
child order across the group. It rebuilds each source, calls the resolver
once, checks the returned value and distributes the leaves back into the
group. The pass then continues before the group. In the `group` test,
one source contributes `01` and the other changes to `10` at 2 ns.
The function sees two complete words and returns `11`.

The [wired-OR example](LeanVHDLTest/Examples/LeanFiles/SharedBus/Resolution.lean)
declares a local function named `resolved`. It affects only the subtype
that selects that declaration. At 3 ns the same two sources produce `X`
on the IEEE wire and `1` on the locally resolved wire.

The [simulation structures](LeanVHDL/Simulation/Basic.lean) keep distinct
tables because one signal may have several drivers, and each driver may
have many future transactions.

| Where to look | Index | What lives there |
| --- | --- | --- |
| `kernel.design.objects` | Object ID | Instance, declaration, subtype and initial value |
| `state.values` | Object ID | Effective signal value, including a reconstructed vector. Other entries retain their initial values |
| `state.history` | Signal slot | Current and previous values, last event and last activity. Implicit signals follow the explicit leaves |
| `state.drivers` | Driver index | Current contribution of one source to one leaf |
| `state.pending` | Driver index | Ordered future transactions for that contribution |
| `state.timers` | Implicit signal index | Pending attribute updates |
| `state.processes` | Process ID | Instructions, remaining work, locals, wait condition, sensitivity, deadline and postponed status |
| `process.locals` | Declaration ID within this process | Current value of a process variable, loop parameter, subprogram parameter or local |
| `storage.heap` | Allocation address | Designated value and array bounds |
| `storage.members` | Protected object identity | Private bindings indexed by declaration ID |
| `storage.handles` | File object identity | External name, mode and cursor |
| `storage.files` | External name | Ordered values that survive a close and reopen |

`processLocals` seeds the process variables from the owning instance once.
`Locals` pairs each declaration with its current `Operand`, newest first.
The `value` field holds the contents. The `indices` field holds the actual array ranges.
A read uses the declaration selected during analysis. Spelling plays no
part in this lookup. Searching `state.values` for the example's `n` would
report its initial value even after a successful increment.

### Access values, files and protected state

The [scheduler](LeanVHDL/Simulation/Scheduler.lean) initializes storage
once per run. It reserves identities for INPUT and OUTPUT and assigns a
distinct slot to each elaborated object. Allocators and local file or
protected declarations draw fresh identities beyond those slots.
Initializers that require a live store run in elaboration order before
any process executes its first statement. The scheduler passes the
updated store to the next activation in the same delta. Signal drivers
continue to follow the ordinary update cycle.

#### Access values

[Allocation](LeanVHDL/Simulation/Access.lean) checks both the allocated
subtype and the designated subtype, retaining actual array bounds with
the operand. Assignment copies an address. Consequently two separate
allocators with equal contents compare unequal, while a copy compares
equal to its source. For a target such as `head.tail.data`, the last
dereference selects the heap entry and the remaining field selects a
position within it. A procedure captures this address and its selectors
on entry. Its writer updates the current entry on return, preserving
changes made through aliases to other fields. DEALLOCATE removes the
entry and sets its actual to null. Addresses are never reused in a run.
The runtime diagnoses both null and stale dereferences. See
[IEEE 1076-2008 §5.4](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=67).

#### Files

The [index](LeanVHDL/ResolvedCore/Index.lean) records implicit declarations
for each file type. Analysis enables exactly one READ profile based on the
element constraint. It resolves FILE_OPEN with or without a status
parameter and inserts READ_MODE when omitted. Compilation dispatches
by declaration identity, preserving ordinary overloads with the same
spelling. A formal borrows the caller's handle. Two distinct file
objects can have different cursors into one external image. A return
closes owned local files, including on an early return. A wait retains
the frame and its handles. [File instructions](LeanVHDL/Simulation/Files.lean)
implement the transfer rules in
[§5.5.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=69).

An initializer can consume a record before the first process runs.
`Simulation.runFiles` and the CLI supply the input records to the
[elaborator](LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean).
The [file store](LeanVHDL/ResolvedCore/Semantic/FileStore.lean) keeps
the connection, its cursor and its external records together. The
scheduler resumes that store without reopening any of its files.
The [fileInitial test](LeanVHDLTest/Simulation/Initialization.lean)
writes 11 and 23 through a formal, reopens the file for reading and
uses the first value for a constant. The process must then read 23.

The two standard streams occupy handles 0 and 1. Design objects use
even handles from 2 onward. Files in shared protected objects use odd
handles from 3 onward because their number is independent of the number
of design objects. A private file is identified by its receiver's path
and the declaration of the file. The runtime starts allocating local
handles beyond both sets of identities.

For `READ(l, bits(2 to n+1), good)`, the process evaluates the two
endpoints at the call site. [Variable capture](LeanVHDL/Simulation/Bindings.lean)
saves the path for both the selected length and copy-back. The
[TEXTIO reader](LeanVHDL/Simulation/TextIO/Compile.lean) builds an OUT
formal using the default element and the selected length. Neither the
enclosing variable's width nor a previous call's width determines how many
characters to consume. A failed conversion with `GOOD` preserves the unread
line and the elements outside the target. The target's own contents are
undefined on failure.

#### Protected objects

The index keeps the interface and implementation in separate regions.
A selected name can see only public methods. Profile matching links a
method declaration to a conforming body. The resolved call records
the receiver separately from the explicit arguments. This lets two
objects share method code while keeping their data independent.
Only protected variables can be shared in
[VHDL-2008 §6.4.2.4](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=84).

[Receiver binding](LeanVHDL/Simulation/Objects.lean) maps private
declarations to the selected object's storage. An unqualified helper
inherits those bindings. Local declarations inside a method still
belong to the call frame. A protected object passed to a procedure
retains its identity. The interpreter runs a process until suspension,
return or termination. Validation rejects waits in methods and follows
procedure calls to reject indirect suspension. Together these rules
keep a method execution exclusive under the cooperative scheduler.
The [scoreboard](LeanVHDLTest/Examples/LeanFiles/Verification/Scoreboard.lean)
separates writes and observations in time so its result is independent
of runnable process order.

### From typed statements to instructions

[`prepareProcesses`](LeanVHDL/Simulation/Process.lean) compiles each process
in ID order. The [compiler context](LeanVHDL/Simulation/Bindings.lean)
keeps the process ID for driver lookup and the current instance for object
lookup. It also tracks object subtypes, loop parameters, signal formal
bindings and the active chain of subprogram bodies.

A compiled `ReadValue` takes a signal snapshot and the current locals.
This defers reading `n` until the instruction executes. A variable target
computes a `WriteValue`, which takes a value and returns updated locals
after checking the target constraints. A signal assignment identifies
the process's driver indices and produces a queue update. Compiling a
statement fixes how to find the data while leaving the values free to
change between executions.

### How a process wakes up

| Source form | Compiled behavior |
| --- | --- |
| `process(a, b)` | Append a suspension on the selected slots of `a` and `b` |
| `process(all)` | Append a suspension on the deduplicated set of slots read by the body |
| `process` without a list | Execute explicit waits, including waits inside called procedures |
| `wait on a until b for t` | Listen to `a`, test `b` on an event, and save an absolute deadline |
| `wait until b` | Derive sensitivity from signal reads in `b` |
| `wait for t` | Resume at the deadline, advancing one delta for zero duration |
| `wait` alone | Suspend indefinitely |

For `process(all)`, [allSensitivity](LeanVHDL/ResolvedCore/Semantic/Concurrent/Sensitivity.lean)
examines every branch and walks the reachable procedure and function
bodies. The visited set uses body scopes to terminate recursive call
graphs. A signal formal is represented by its actual at the call site.
Other reads, including those in return expressions, contribute their
own signal identities. A subprogram in another design unit cannot hide
a read of a nonformal signal from an all-sensitized process. The check
uses the enclosing design unit even when both units share a source file.

[Equivalent concurrent statements](LeanVHDL/ResolvedCore/Semantic/Concurrent/Sensitivity.lean)
have their own sensitivity rules. For example, a concurrent assignment
does not wake solely because a signal in an `after` expression changed.
An implicit signal such as `a'stable(5 ns)` can change on expiry even
when `a` is idle. Its reader listens to the implicit signal's slot.
A static selection in a sensitivity list observes just its selected
leaves. A dynamic index can occur in an expression, where changes to
the index can also affect the result. It cannot appear in an explicit
sensitivity list.

### Reading and updating local arrays

The [process compiler](LeanVHDL/Simulation/Process.lean) reads a process
variable from the current frame. Constants and generics use elaborated
values. Signal reads use the live driver network. All three can have the
same VHDL array type, so the object class determines where to read.

The [selection code](LeanVHDL/ResolvedCore/Semantic/Concurrent/Selections.lean) works in
declaration order. For an ascending range the offset is the index rank
minus the left rank. For a descending range the subtraction reverses.
Ranks let integer and enumeration indices use the same calculation.

Consider `m(3 downto 2, -1 to 1)`. The position of `m(2, 0)` is
`1 * 3 + 1 = 4` in a flat list of six elements. Each subscript is checked
before it contributes to the position. Flattening first would let
`m(3, 2)` address the first element of the next row. The second dimension
also supplies the result of `m'length(2)`. A two-by-three source and a
three-by-two destination have the same total length, so whole matrix
assignments must retain the individual lengths through the subtype check.

An array of arrays has a different representation. In `rows(i)(j)` the
first selection returns an array value. The next selection uses the
inner array's range. In `rows(2 to 2)(1)`, the immediate prefix has just
one valid index, 2, even if the original `rows` includes 1. This is the
distinction exercised by Billowitch `tc1127`. A null slice has no elements
and needs no endpoint lookup. The direction must still agree with its
prefix.

For a variable target, the [binding pass](LeanVHDL/Simulation/Bindings.lean)
compiles each index to a reader. At execution the readers produce a list
of positions and slice spans in prefix order. A procedure retains this
list across waits. Copy-back rebuilds the selected part of the caller's
**current** value. Saving the old array at call entry could undo a write
to another row during the call. The [array tests](LeanVHDLTest/Simulation/Arrays.lean)
change both the index and a separate row inside a suspended procedure.

### Array bounds at call boundaries

The process compiler returns a reader for an [`Operand`](LeanVHDL/Simulation/Basic.lean).
An operand pairs the current value with the actual ranges of its array
dimensions. The ranges live in the same frame slot as the value. Two
calls to the same function can therefore see different left bounds,
directions and lengths. A function returns its operand before dropping
the frame. The caller can index the result directly or pass it to
another unconstrained formal without calling the function a second time.

1. On entry, match the actual to the formal. An open formal keeps the
   actual ranges. A constrained formal maps elements by position into
   the declared ranges. A constrained matrix checks every length, even
   if the product already agrees.
2. `compileSubtype` in [Bindings](LeanVHDL/Simulation/Bindings.lean)
   separates bounds known at elaboration from expressions that depend on
   the current frame. The latter run when control reaches the declaration
   or slice. A local `bit_vector(a'range)` inherits the actual direction.
   For `a'reverse_range(2)`, the analyzed range records dimension 1 in
   zero-based storage. Its endpoints are swapped and the runtime reader
   reverses the direction of that particular dimension.
3. A qualification or conversion to an open array keeps the operand
   ranges. A constrained conversion checks lengths before applying the
   target ranges. No element reordering is required. A conversion between
   different array types still requires compatible element types.
4. A one-dimensional value with unknown bounds can supply its length
   from the element count. A missing matrix shape or an unknown index
   origin cannot be reconstructed this way.

Elaboration and simulation share [selection steps](LeanVHDL/ResolvedCore/Semantic/Concurrent/Selections.lean).
An assignment captures its target positions before changing any variables.
The interpreter evaluates the right-hand side once and distributes its parts
in target order. It reads the current root before each update so assigning
two different elements of the same array retains both changes.

An initializer can call a function whose body invokes a procedure.
At each call, `captured` selects bindings from enclosing declaration
regions. A recursive call gets a new set of formal and local bindings.
For a variable parameter the interpreter records the caller's target
and indices before entry. It applies the saved destinations after a
normal fall-through or explicit procedure return. The [initializerCall
example](LeanVHDLTest/Simulation/Initialization.lean) changes an array
index in the same call that updates the element at its original value.

The elaborator gives each shared protected object its own private fields.
Two counters of the same type share the declaration of `total`, so its
declaration ID alone cannot identify the variable. The interpreter first
selects the receiver by its elaborated object ID and the path of any
private protected variables. It then selects the field by declaration ID.
An unqualified helper inherits the current receiver. An explicit call on
a second counter selects that counter for the duration of the call. The [counter test](LeanVHDLTest/Simulation/Initialization.lean)
checks both counters before and after the first process changes one of them.

A procedure with a protected variable parameter borrows the caller's
receiver. The procedure can change it immediately, even when another
parameter refers to the same object. A local protected declaration gets
a fresh identity on every invocation. The interpreter discards these
temporary identities before publishing the state of the shared objects.

An impure initializer can read the initial value of a signal already
elaborated in its enclosing instance. Each initializer takes a snapshot of
the current private fields and [access storage](LeanVHDL/ResolvedCore/Semantic/Concurrent/Storage.lean).
Only evaluation of the declaration commits its changes and reports.
Evaluating a call to infer a result's bounds leaves the snapshot unchanged.
File cursors follow the same rule. A trial evaluation that reads the
first record leaves that record available to the declaration itself.

A bound in an explicit subtype indication can itself call an impure
function. The [elaborator](LeanVHDL/ResolvedCore/Semantic/Concurrent/Elaborate.lean)
executes a named constraint at its declaration. The cache key pairs the
declaring instance with the subtype ID. Lookup follows lexical parents,
then checks for a shared library package. A subtype alias can reuse that
result. An inline constraint belongs to each object declaration. An open
dimension still takes its bounds from the actual. The
[bound checks](LeanVHDLTest/Simulation/Language.lean) count calls even when
the returned bounds happen to be identical.

When running directly from source, [`Simulation.prepare`](LeanVHDL/Simulation.lean)
passes the stopping threshold into the declaration evaluator. A stopping
message immediately unwinds the call with the messages so far and the
current file state. The trace has no signals because the network does
not yet exist. A later failing `FILE_OPEN` cannot replace that message.
Analysis errors still precede elaboration. The separate API for constructing
a reusable checked design must complete elaboration, so it has no threshold.

A record field's constraint belongs to the record type. A function-local
constraint instead has a new lifetime on each call. The initializer
interpreter keeps it in the current evaluation context and captures only
enclosing declarations. The process interpreter saves each named array range
in the current activation before entering the next declaration. A recursive
call hides that slot until it returns. [`activationBounds`](LeanVHDLTest/Simulation/Language.lean)
counts the calls to the bound function and checks the lengths on return
through both interpreters.

The checked design can be run with different severity thresholds. Each
initializer report or failed assertion keeps the file state at that point.
If the run stops there, the [scheduler](LeanVHDL/Simulation/Scheduler.lean)
uses that state for file exports. Otherwise it uses the final state from
elaboration. [`fileCutoff`](LeanVHDLTest/Simulation/Language.lean) runs the
same design three times, stopping, continuing and stopping again.

An allocation records the designated subtype and array bounds. For an
INOUT actual such as `p.all`, the target keeps the original address through
copy-out. DEALLOCATE releases that cell and nulls the actual. Reallocating
through `p` uses a new address, so an old alias still triggers a diagnostic.
The validator checks each frame against the protected body, including
the order and subtype of the fields. It follows each nested variable
once and rejects extra frames. At time zero the scheduler assigns fresh
handles to the nested receivers and imports live heap cells at their
original addresses. It reserves the entire address range, including
released cells, before the first runtime allocation. Each run starts with its own copy of this
state. It does not execute the private field initializers a second time.

A scalar subtype check belongs to the expression or assignment that
introduced it. If `small` spans 0 through 4, assigning `small'(x)` to
an INTEGER must still fail for `x = 5`. Constant folding preserves the
check when a bound depends on a generic. The elaboration interpreter
evaluates the bound in the current call frame. It also checks the
formal parameter on entry and the destination after variable copy-out.

During elaboration a pure function returns an expression and its lexical
frame. This lets the elaborator recover the ranges of an open constant
initialized with a function call. For a constrained matrix initializer,
the elaborator checks the source dimensions before constant folding can
reduce the expression to a flat list. Initialization failures stop the
design before any process starts.

The [aggregate benches](LeanVHDLTest/Simulation/Aggregates.lean) pass
a matrix through two functions, index the returned object and attempt
to assign a 2×3 result to a 3×2 variable. The last operation must fail.

### Building aggregates and distributing assignments

[Expression analysis](LeanVHDL/ResolvedCore/Semantic/Analyze.lean)
takes the first dimension of a matrix and creates an internal type for
the trailing dimensions. This type has no source declaration and adds
no name to the current scope. Resolving each row against that type
lets the same algorithm handle a cube and a matrix. A row of characters
can also be a string or bit string literal. Inferred row ranges must
agree on both endpoints and direction. An array of separately declared
arrays keeps the element type and its nested values.

A positional aggregate starts at the left bound. Named choices must
cover a contiguous range unless `others` fills the remaining positions.
The analyzer checks duplicate choices and requires a constrained
context for `others`. The elaborator and process compiler share
[`aggregateOrder`](LeanVHDL/ResolvedCore/Semantic/Concurrent/Evaluate.lean).
The shared evaluator reads each array-valued association once. Its
actual length determines how many positions it occupies. An open
positional result starts at the index subtype's left bound. A single
range choice can use a parameter to establish its length at runtime.
The position plan then reuses the saved array values. Scalar expressions
run once per covered position. A null range needs no scalar evaluation.
[The association tests](LeanVHDLTest/Simulation/ArrayAssociations.lean)
include a function that reports each time it runs.

An unconstrained port takes its bounds from its actual. Each instance
evaluates RANGE and REVERSE_RANGE with that direction. A generic can
also set the left bound of the index subtype itself. The resolver then
retains a symbolic right endpoint. It offsets the left position by the
number of elements minus one, reversing the sign for a descending range.
The [generic index example](LeanVHDLTest/Simulation/ArrayAssociations.lean)
checks a string literal and a positional aggregate against the same
descending subtype.

For an aggregate on the left of an assignment, [statement analysis](LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean)
uses the source expression to establish the composite type. It resolves
the targets in the original lexical scope. [Target validation](LeanVHDL/ResolvedCore/Semantic/Behavior/Validate.lean)
checks each object's class and mode, requires locally static names and
compares paths within a common root declaration. Paths identify record
fields by declaration ID and array positions by closed intervals.
Overlapping intervals are an error, as is naming both a whole object
and one of its subelements. A concurrent target cannot mix guarded and
unguarded signals.

For `(p(1), p(0)) := p`, the two destination paths and the source value
are captured in the original frame. [Distribution](LeanVHDL/ResolvedCore/Semantic/Concurrent/Selections.lean)
pairs the two source elements with those paths. Each write rebuilds the
current value of `p`. The updated frame becomes visible only after all
writes succeed, so the first write cannot change the second source.

For the [Gray code lookup](LeanVHDLTest/Examples/LeanFiles/Arrays/GrayCode.lean),
driver discovery visits `high_bit` and `low_bit` separately. The process
evaluates one waveform, checks each part against its destination and
projects the resulting values onto the two drivers at the same time.
Splitting this into two independent source statements could evaluate a
function twice and change which signal reads contribute to sensitivity.

### Record fields and mixed selections

A record type owns a scope for its fields. A variable named `tag` in a
process has no bearing on the meaning of `p.info.tag`. The
[analyzer](LeanVHDL/ResolvedCore/Semantic/Analyze.lean) resolves the
prefix first and looks up the field on its record type. Each `.field`
expression stores the field declaration ID and the selected subtype.
The same prefix is retained for attributes, including `rows(i).data'length`
and `rows(i).data'range`. The range belongs to `data`.

Analysis assigns a named aggregate's expressions to fields, diagnoses
missing and duplicate associations, then puts the items in declaration
order. A group of choices can share an expression if their fields have
the same base type. Each field retains its own subtype. For example, an
`others` choice can supply both a `natural` and a `positive` field. A
value of zero fits only the first field. The compiler emits one reader
per associated field and checks the resulting value against the concrete
record subtype.

During process compilation, [`SelectionStep.recordField`](LeanVHDL/ResolvedCore/Semantic/Concurrent/Selections.lean)
translates the declaration ID into a field position. The
[packet buffer](LeanVHDLTest/Examples/LeanFiles/Records/PacketBuffer.lean)
stores an array of records in a process variable. Its assignment
`slots(address).info.valid := '0'` proceeds in three steps.

1. Evaluate `address` in the current activation and locate the array element.
2. Select the positions of `info` and then `valid` within their respective records.
3. Replace `valid`, rebuild the header and packet, then replace the array
   element. Check the reconstructed value before updating the local frame.

The same path representation serves reads, variable assignments and
procedure outputs. In the [copy-back test](LeanVHDLTest/Simulation/Records.lean),
a procedure waits, writes a sibling field and changes the index. The
destination retains its original index. Applying that path to the
current array on return preserves the sibling field.

## Execution and suspension

[`ProcessState.resume`](LeanVHDL/Simulation/Execute.lean) runs one activation.
The immutable `body` is the restart point. The list `rest` holds the work
still to do. Each instruction consumes budget, removes itself from the
front and can prepend more instructions. A branch prepends its selected
arm. A `case` evaluates its selector once and prepends the matching arm.
Reaching the end of a process restarts its body with the current locals.

A variable assignment evaluates the expression and updates the binding
during this activation. A subsequent statement sees that change. For an
overlapping slice assignment the right-hand side is available before the
destination is replaced. A signal read continues to see the activation's
snapshot, even if a previous instruction has scheduled a transaction.

### Scope entry and exit

A loop or call saves the length of the outer bindings. New bindings go
at the front. On exit, `leave` drops the excess prefix of the **current**
list. Restoring a saved copy of the old list would undo assignments made
to an outer variable inside the loop or procedure.

- A `for` loop computes its bounds on entry. A null range skips the body.
  Each iteration binds the parameter in the declared direction and leaves
  an `endLoop` instruction carrying the loop scope and remaining iterations.
  A `while` loop schedules its test again at the end of the body.
- A taken `next` or `exit` searches the continuation for the `endLoop`
  with the resolved scope ID. Both drop bindings through that scope.
  `next` schedules the continuation of the selected loop. `exit` continues
  after it. An inner loop with another label cannot intercept the transfer.
- Entering a procedure prepends its instructions and an `endCall` marker
  before the caller's remaining statements. A bare `return` skips to that
  marker. This gives early return and ordinary completion the same
  cleanup and copy-back behavior.

### Values and signal identities across a call

[`subprogram`](LeanVHDL/Simulation/Subprogram.lean) resolves the body and
uses its formal declarations. A package specification and body can give
the same parameter different declaration IDs. Binding the specification's
ID would leave the body's reference unbound.

1. Evaluate constant inputs and variable inputs in the caller's environment.
   An `inout` variable starts with its actual value. An `out` variable
   starts with its subtype default. Check each value against the formal.
2. For each writable variable actual, prepare a destination in the caller.
   For `p(v(i))`, the selected position is fixed on entry. A change to `i`
   during the call cannot redirect the result. Supported targets include
   a whole variable, a field, an indexed element, a static slice and
   combinations of these selections.
3. Bind signal inputs to observations and writable signal parameters to
   the selected signal leaves. This preserves signal identity, including
   activity and events. A write uses the calling process's drivers.
4. Initialize local constants and variables in declaration order on every
   call. An initializer can use a previously initialized binding.
5. On suspension, save the locals and the remaining instructions, including
   `endCall`. On return, recover the caller bindings, read each output from
   the callee bindings and apply its saved writer to the caller. The actual's
   constraints are checked when writing back.

At 5 ns, A's continuation still contains the end of `increment`, its call
marker and `q <= n`. The active `x` is 2. At 6 ns, `endCall` writes 2 to
`n` before the assignment reads it. Restarting at the process entry on
timeout would lose both the copy-back and the assignment.

`runFunction` uses the same interpreter synchronously with a fresh frame
and the caller's remaining instruction budget. Returning a value completes
the expression. Reaching the end without a value gives `missingReturn`.
A function cannot suspend. An impure function declared inside a process
can schedule transactions on that process's drivers. The activation owns
the pending transactions. An outer assignment first evaluates its
operands, then projects its waveform onto the queues left by those
operands. Keeping a private copy of the old queues would discard a write
performed by an impure function. The signal snapshot stays fixed until
the next update phase.

Recursive calls bind the same declaration IDs again in a new frame.
Lookup and assignment use the nearest binding. The compiler defers a
recursive call until execution takes that branch. It retains the call
site's signal associations and uses the completed implicit signal
registry, including attributes later in the same body. In the `swapped`
test, `pulse(b, a, n - 1)` must write to the second of the original
two actuals. Reusing the first invocation's compiled destinations would
write to the first actual instead. Procedure output writers and caller
values survive suspension.

An impure function can update a captured process variable. Returning
discards the callee's own parameters and local variables. Updated caller
bindings remain available to subsequent reads in the expression. The
interpreter merges those updates before changing frames, suspending or
committing a variable write. This order matters for `write(row, f(x))`.
Restoring the old `row` after appending the field would lose the output.
The `text` bench checks that two writes produce `34`.

### Propagate a converted output

For `to_flag(q) => to_code(x)`, `q` belongs to the child interface.
Both functions and `x` are resolved in the caller. A conversion can
change the number of scalar leaves, so elaboration retains a whole-port
connection. During the outward pass the [network](LeanVHDL/Simulation/Network.lean)
reconstructs the driving value of `q`, evaluates `to_flag` and contributes
one source to `x`. During the inward pass it applies `to_code` to the
effective value of `x`. Each result must fit the receiving subtype before
it is split into leaves. Neither pass schedules an extra transaction.

### Messages inside an activation

The [behavior analyzer](LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean)
checks the assertion condition against `BOOLEAN`, the message against
`STRING` and the level against `SEVERITY_LEVEL`. The process compiler lowers
both statements to `Instruction.emit`. A missing condition denotes an
unconditional report. Each operand is a compiled read, so it sees the
current local values and the signal snapshot when the instruction runs.
If the assertion succeeds, neither optional expression executes.

[Scalar conversions](LeanVHDL/Standard/ScalarText.lean) use the resolved
type identity to find enumeration literals and physical units. Elaborating
a generic actual and reading a process variable both supply the actual value
to the same conversion. A static expression can supply it during analysis.
The spelling of a type name alone cannot select a STANDARD overload.

An attribute keeps the subtype of its prefix even if its result type is
wider. For example, with `subtype digit is integer range 0 to 9`, assigning
`digit'value("12")` to an INTEGER still fails. [The evaluator](LeanVHDL/ResolvedCore/Semantic/Eval.lean)
checks the argument of IMAGE and POS, the result of VALUE and VAL, and
both the argument and result of SUCC, PRED, LEFTOF and RIGHTOF. A null
range admits no value. LEFTOF and RIGHTOF follow the declared direction.
When a generic supplies a bound, static evaluation defers the operation
until the instance supplies that generic.

A predefined conversion producing STRING supplies bounds from 1 to the
length of its result. The runtime reader computes both from one evaluation.
A user function can return a string with other bounds. The function call
retains those bounds. [REAL formatting](LeanVHDL/Standard/RealFormat.lean)
parses one conversion specification, limits field width and precision,
then rounds the represented value before choosing the exponent for G.
TEXTIO.WRITE with FORMAT appends that text directly to the line.

For `process(all)`, the read set includes signals mentioned in the report
and severity expressions, including arguments to attributes such as
`integer'image(count)`. A concurrent assertion has its own equivalent
process, sensitive to the condition. Elaboration retains its statement
path so two assertions in the same architecture can be distinguished.

[Execution](LeanVHDL/Simulation/Execute.lean) appends messages to the
activation that owns the current process ID and path. Nested function
calls share the activation. The statement supplies the source index and
byte span. Consequently a call to a procedure defined in a different
unit reports the caller's instance path and the callee's statement site.
The scheduler also keeps messages from functions in wait predicates,
even when the predicate is false and the process stays suspended.

An object initializer can execute a report or fail an assertion before
the first process starts. The elaborator records each message with its
instance path when it evaluates the initializer for its value. Inferring
the bounds of a function result never publishes a message. The scheduler
loads these messages in order before appending the initial resolution
messages. Both carry a null process ID. The severity cutoff retains the
triggering message and prevents process activation.

The severity stop can unwind an arbitrary expression. The runtime keeps
the activation log outside that control transfer, so the scheduler can
append it to the trace before returning `severityLimit`. Earlier signal
updates remain visible. The scheduler skips later processes and refuses
to step the stopped state. A simulator diagnostic such as an illegal index
still follows the ordinary `Result` error path. These rules concern timed
execution. Compile-time evaluation of static expressions is a separate pass.

See [assertions and reports](ImplementationNotes.md#assertions-and-reports)
for the default policy and [message regressions](LeanVHDLTest/Simulation/Messages.lean)
for the checks on nested calls, source paths and immediate stops.

### Explicit simulation control

The [standard declarations](LeanVHDL/Standard/Declarations.lean) provide
two overloads each for STOP and FINISH. Procedure resolution handles the
argument list, including a named `status` actual. After resolution,
[`environmentProcedure?`](LeanVHDL/Standard/Operations.lean) checks that the
procedure belongs to the external ENV package in STD. A local `stop`
procedure with the same spelling still uses its VHDL body.

The [compiler](LeanVHDL/Simulation/Process.lean) lowers a recognized call
to `Instruction.terminate`. No frame or foreign body is needed. The compiler
inserts a subtype check for the INTEGER formal and includes reads of the
argument in `process(all)` sensitivity. At execution the optional expression
is evaluated once in the current frame. The simulator records the result,
instant, process identity, path and origin in an `ExitRequest`.

The same control transfer that preserves the log on a severity stop carries
`.stopped request` or `.finished request` out of a nested procedure. The
scheduler keeps earlier messages and the current batch of committed signal
updates. It skips the caller's remaining instructions, later processes,
and future updates. This also applies during initialization and postponed
execution. `State.nextTime?` returns `none` for an interrupted state and
`State.quiescent` stays false, since pending work may remain.

The [termination suite](LeanVHDLTest/Simulation/Termination.lean) runs both
procedures, rejects an out-of-range status and starts a fresh simulation in
the same Lean process. The optional GHDL executable runs separately from
all of these steps.

## Signal updates and scheduling

### Force and release

A force masks a value until a release. In the
[temporary fault example](LeanVHDLTest/Examples/LeanFiles/Scheduling/ForcedSignal.lean),
`wire` stays low from 1 ns to 4 ns even though its driver receives a one
at 2 ns. The process sees zero immediately after executing `release`.
The next delta reveals the driver's one without another assignment.

1. [Analysis](LeanVHDL/ResolvedCore/Semantic/Behavior/Analyze.lean)
   lowers conditional and selected force expressions through the existing
   branch and case instructions. Only the chosen expression runs. A
   conditional statement with no matching alternative schedules nothing.
   Release takes neither a value nor a condition.
2. [Mode checking](LeanVHDL/ResolvedCore/Semantic/Behavior/Validate.lean)
   uses the target declaration. A local signal or an input defaults to
   `in`. An output, bidirectional or buffer interface defaults to `out`.
   A signal parameter keeps its formal mode when its slot comes from the
   actual. An input port permits an effective force even though an ordinary
   signal assignment to the port would be illegal.
3. [The compiler](LeanVHDL/Simulation/Force.lean) samples the value,
   evaluates the target selectors and checks the selected subtype.
   It distributes the value in positional order to the actual scalar
   slots. A request can cover a whole resolved composite, but cannot
   split one resolution group. The compiler checks the actual view again
   for formals that hide the underlying resolver.
4. [Scheduling](LeanVHDL/Simulation/Scheduler.lean) collects requests from
   all activations, keyed by slot and side. Requests alone schedule
   a delta. Each process reads the old snapshot until the update.
   Release precedes force on the same side in a batch. For repeated
   forces LeanVHDL keeps the last sampled value in execution order.
   Avoid depending on the order of independent processes.
5. [Propagation](LeanVHDL/Simulation/Network.lean) updates driver queues
   normally, even while a force is held. A driving override takes effect
   before passing a port's contribution to its parent. An effective
   override takes effect on the return pass, before child inputs read
   that signal. A register retains its driving value independently of
   any masked effective value. A fresh request counts as activity. An
   event still requires a change in the effective value.

The two maps are independent of process driver ownership. A different
process can release a force, and `S'DRIVING_VALUE` still reports the
calling process's driver. See the [standards ledger](VHDL2008StandardVsGHDL.md#force-and-release)
for the observed GHDL differences.

### Guarded signals

A block condition introduces an implicit Boolean signal named `GUARD`.
The condition, the assignment controlled by the guard and the guarded
target have distinct lifetimes. Consider the
[bus and register example](LeanVHDLTest/Examples/LeanFiles/Scheduling/GuardedBus.lean).
The condition reads `enable` in the enclosing architecture. The block
owns the implicit signal. Its two assignments each own a driver on a
different signal in the architecture.

1. **Bind the names.** The [index](LeanVHDL/ResolvedCore/Index.lean)
   enters the implicit declaration at the start of the block's declarative
   part. [Analysis](LeanVHDL/ResolvedCore/Semantic/Concurrent/Analyze.lean)
   resolves the condition at the enclosing point, before the block's
   interface declarations. A nested condition can therefore read the
   parent's guard while assignments inside the nested block see their
   own guard. An explicit Boolean signal named `GUARD` also works.
   An implicit guard cannot acquire a source through an assignment
   or a child output.
2. **Check disconnection specifications.** The
   [disconnection analyzer](LeanVHDL/ResolvedCore/Semantic/Concurrent/Disconnection.lean)
   retains the declared type mark separately from the base type and
   any anonymous constraint. It checks locally static names, the
   declarative part and the order of declarations. A slice keeps the
   prefix's mark. Indexing and field selection use the component's
   subtype. A matching `bus` port is eligible in its declaration region.
3. **Specialize per instance.** Elaboration evaluates the static delay
   with the instance's generic values. It maps each selected scalar to
   femtoseconds by object index and leaf path. This distinguishes two
   instances of one declaration and two positions in one vector.
   `others` skips positions already assigned a delay. A second explicit
   match is an error. Missing entries mean zero delay. Hierarchy
   validation recomputes the map and checks each guard against its block.
4. **Compile the dependency order.**
   [`compileGuards`](LeanVHDL/Simulation/Process.lean) visits parents
   before children. It schedules any implicit attributes read by a
   condition before evaluating that condition. It then propagates the
   result through directly connected inputs. A descendant can read
   these values in the same cycle. The condition evaluator uses the
   block's scope, an empty local environment and a reserved identity
   outside the process table. It cannot inherit a process's variables
   or take ownership of its drivers.
5. **Observe activity.** [`State.updateImplicit`](LeanVHDL/Simulation/Implicit.lean)
   initializes the guard before the first process activation. Later it
   reevaluates when a referenced signal is active, even if its value is
   unchanged. The guard can itself be active without an event. The
   scheduler completes this work before resuming sensitive processes.
   An extra assignment process here would introduce a spurious delta.
6. **Run the equivalent process.** Sensitivity includes the guard and
   the assignment's inputs. A true guard executes the original statement.
   A false guard skips the selector, conditions and waveform expressions.
   An ordinary target keeps its queue. For a `bus` or `register` the
   process selects its target and projects one inertial null transaction
   per scalar, even if the enabled assignment uses transport. A zero
   delay takes effect in the next delta.

A [null transaction](LeanVHDL/Simulation/Waveform.lean) disconnects a
driver. The driver keeps its identity and its future queue. The next
value reconnects it. A driven `'Z'` still contributes to resolution.
In Lean, `Transaction.value` and the driver entries in `State` and
`Snapshot` use `Option Value`. Two null transactions compare equal
during inertial rejection.

[Network resolution](LeanVHDL/Simulation/Network.lean) omits disconnected
sources. When every driver disconnects, a register retains its previous
driving value and a bus calls its resolution function with an empty
array. That function determines the result. For a single resolution
function covering a composite, one source must contribute either all
its leaves or none. Element resolution instead treats each position
independently. A process can query its own connection with `S'DRIVING`.
All selected leaves must be connected, which holds for a null slice.
Reading `S'DRIVING_VALUE` on a disconnected driver is an error.

### Build the projected waveform

At a signal assignment the process evaluates the waveform values, delays
and rejection limit using its current locals and snapshot. It converts
delays to absolute femtoseconds and separates the assigned value into scalar transactions
for the selected drivers. A later change to a variable cannot change a
transaction already evaluated. [Waveform compilation](LeanVHDL/Simulation/Waveform.lean)
collects all the elements before projection. It uses the pending queues
after evaluating the operands so an impure call's effects survive.

[`Transaction.project`](LeanVHDL/Simulation/Projection.lean) updates one
driver's future queue at a time. Let `T` be the time of the first new
transaction.

1. Discard old pending transactions at or after `T`.
2. Transport retains all earlier ones. For inertial delay the default
   rejection interval is the first delay. An explicit limit must fit that
   delay. Keep old transactions strictly before `T - reject`, plus the
   uninterrupted suffix of earlier transactions whose values match the
   first new value.
3. Append the entire new waveform. The marking rule applies to old pending
   transactions. A short pulse written within one new waveform survives.

A committed driver value lives outside this queue. A new assignment cannot
cancel a transaction that has already taken effect. Two different drivers
of a resolved signal also cannot cancel each other's future transactions.

### One simulation cycle

[Initialization](LeanVHDL/Simulation/Scheduler.lean) sets the driver values,
propagates the network, creates histories and implicit signals, and runs all
ordinary processes followed by all postponed processes. Every process gets
this first activation, including processes with sensitivity lists. Writes
scheduled for time zero become visible on a later delta.

Each call to `step` then performs the following operations in order.

1. **Choose the instant.** `State.nextTime?` takes the minimum across driver
   queues, attribute timers and process deadlines. An empty set leaves the
   state unchanged. At the same physical time increment the delta. At a
   later time start at delta zero.
2. **Commit the batch.** Consume all driver transactions due at that time
   before computing any new effective values. Track which drivers were
   active even if they drove their previous values.
3. **Propagate through ports.** Direct connections require the actual
   before the formal in the network. A reverse pass combines driving
   contributions toward the parent. A forward pass distributes effective
   values to input and bidirectional ports. A direct connection therefore
   adds no delta. In the example both parent outputs change at 6 ns Δ1.
4. **Record activity and events.** [History](LeanVHDL/Simulation/History.lean)
   records activity for a driven leaf and an event only for a change of
   effective value. A write of the existing value matters for `'active`
   and `'quiet` even when no waveform transition is visible.
5. **Update implicit signals.** [Attribute handling](LeanVHDL/Simulation/Implicit.lean)
   shares slots for equivalent observations and processes dependencies in
   order. `'stable` reacts to events and `'quiet` to activity. A fresh trigger
   at an expiry takes precedence over restoration. A zero interval restores
   on a later delta. `'delayed` queues delayed changes and `'transaction`
   toggles once per active cycle. The same ordered pass updates block
   guards and their dependent inputs.
6. **Resume eligible processes.** Construct one snapshot of the instant,
   histories and current drivers. After initialization, the scheduler
   checks deadlines and sensitivity slots before allocating the process
   context. A due timeout resumes the process. Otherwise a sensitivity
   event is required and the wait condition, if
   present, must hold. A false condition leaves the original deadline in
   place. Several causes in one cycle produce one activation. Processes
   see the same signal values while their assignments update future queues.
7. **Finish postponed work.** A triggered postponed process becomes ready
   and loses its old timeout. Its readiness survives intervening deltas,
   even if the condition later becomes false. Run it once when ordinary
   work at this time settles. After initialization, a postponed process
   that would force another immediate delta gives `postponedDelta`.

The [dual-clock RAM bench](LeanVHDLTest/Simulation/ClockDomains.lean)
checks the boundary between steps 5 and 6. If both clocks rise in the same
cycle, the read process sees the old word. The writer schedules its update
for the next delta. If the read edge occurs in that next delta, the reader
sees the new word. The two processes share a snapshot only in the first
case. The same rule applies to the two FIFO pointer synchronizers. A
coincident edge samples the old remote pointer.

[`Simulation.run`](LeanVHDL/Simulation.lean) repeats this cycle until the
design is quiescent, execution is interrupted or the next event would
exceed `untilFs`. Unless interrupted, it completes all deltas
at the requested time. If the bound falls between updates,
the trace includes an observation at the bound. Quiescence can finish a
run earlier.

`maxStatements` bounds execution within an activation, `maxDeltas` bounds
successive updates at one physical time and `maxSteps` bounds the whole
run. These distinguish a loop that never waits, a circuit oscillating at
zero delay and a continuously running clock. Exhaustion is a diagnostic.
A deliberate time limit is a successful observation window. The [CLI](Main.lean)
sets these same fields through `--max-statements`, `--max-deltas` and
`--max-steps`. The CLI and Infoview use the same timed scheduler.

After implicit signal updates, [`recordChanges`](LeanVHDL/Simulation/Scheduler.lean#L253)
compares the new effective values with the previous observations. It takes
the trace separately from the kernel and history. Passing the entire state
into the loop would retain the old array during each append, forcing Lean
to copy prior events on every step of a long clock run.

## Traces and the Infoview

A [`Trace`](LeanVHDL/Simulation/Basic.lean) stores each signal's initial
value, a sparse array of effective changes, and the instants reached by
the scheduler. At 6 ns Δ0 the example has an instant but no output change.
Looking only at changes would hide the activation that scheduled the outputs.

Use `Trace.history` for timed changes including the initial value.
`Trace.samples` is the zero-time delta view. `Trace.signal?` accepts an
unambiguous short name or a full path. Here `q` is ambiguous. Use
`bench.a.q` or `bench.b.q` to select a particular port.

[`#trace_vhdl`](LeanVHDL/Widgets/Waveform.lean) obtains the trace once.
The [viewer](LeanVHDL/Widgets/Viewer.lean) uses instants and sparse changes
to construct rows. The display can collapse deltas to settled physical
times or expose intermediate changes. Zooming, moving a measurement
cursor or changing units does not execute VHDL again. Femtosecond counts
cross the JavaScript boundary as strings to preserve integer precision.

[Navigation](LeanVHDL/Widgets/Navigation.lean) matches each signal's origin
to the corresponding input design and translates source offsets to editor
UTF-16 positions. A named design can come from another Lean module.
Without source location information the signal can still be displayed.

### From a composite value to waveform rows

The [lane selector](LeanVHDLTest/Examples/LeanFiles/LaneSelector/Bench.lean)
gives the input signal and its port different bounds. In the parent,
`inputs(3).data` occupies the same relative positions as `inputs(0).data`
in the child. Both have a `3 downto 0` data bus. The two objects have
separate IDs and histories even when their values agree at every instant.

[`Trace.waveforms`](LeanVHDL/Simulation/Channels.lean) projects the
whole-object trace onto scalar rows and buses. Each part stores a
display suffix and a path into the native value. For a matrix the label
uses all declared indices while the path uses one flat element position.
The projection assigns row IDs above all native signal IDs and emits a
sample only if that part changed. At 9 ns `result.valid` rises without
a duplicate sample on `result.data`. The native trace and JSON keep a
single event containing the complete packet. A projected row ID is
meaningful only within that projection.

### From an elaborated vector to an exported trace

[Network preparation](LeanVHDL/Simulation/Network.lean) copies the index
range from the elaborated subtype of each vector object. Two instances
can share a declaration and still have different bounds. Each effective
word follows declaration order. In the viewer, offset zero is the left
index. The next offset advances by one for `to` and retreats by one for
`downto`. Expanding a bus projects only the bits in the visible window.
A bit gets a new sample only when its own literal changes.

The widget keeps two views of the run. The display payload contains the
requested rows. A Lean server reference retains the complete `Trace`.
The [export handler](LeanVHDL/Widgets/Export.lean) receives that reference
and a name and format from the third toolbar row. It has no scheduler
state to advance or process frames to mutate. Filtering, zooming and
source navigation leave the exported signal set and observation times intact.

The [JSON encoder](LeanVHDL/Simulation/Json.lean) preserves object IDs and
chronological arrays. The [VCD encoder](LeanVHDL/Simulation/Vcd.lean) keeps
a pending value per changed object, seeded with initial values at time zero.
It replaces that value on each delta. At the end of the physical time it
encodes the last sample, compares it with the preceding four-state word and
emits only differences. The last timestamp survives a quiet timeout or
explicit stop. Neither encoder replays the design. The
[export tests](LeanVHDLTest/Simulation/Export.lean) check both projections
and the [format notes](ImplementationNotes.md#exporting-a-run) describe
the exact values and file behavior.

### What a settled comparison can see

The [optional timed suite](LeanVHDLTest/Differential/Timed.lean) consumes
the projected rows. GHDL omits record signals from VCD. For the lane
selector the comparison runner adds bit and vector probes to the GHDL
copy, maps their names back to the twelve packet fields and checks those
histories plus the two addresses. The extra delta of each probe disappears
during settlement. All other timed designs run unmodified. For each full path, [settlement](LeanVHDLTest/Differential/Vcd.lean)
first keeps the last value at each physical time, including time zero.
It then drops consecutive repetitions. Applying these steps in this order
removes a change that returns to the preceding value within the same time.

The [glitch example](LeanVHDLTest/Examples/LeanFiles/Scheduling/Glitch.lean)
shows why the delta checks are separate. At 17 fs the driver wakes in Δ0,
raises `pulse` in Δ1 and lowers it in Δ2. The settled history is identical
to a signal that never changed. The [native regression](LeanVHDLTest/Simulation/Comparison.lean)
requires both edges and their exact delta indices before checking the
settled result. A live match alone cannot establish that the driver woke.

## Combinational evaluation

[`Netlist.compileSources`](LeanVHDL/CircuitIR/Netlist/Evaluate.lean)
elaborates the inputs and passes the checked hierarchy to
[`generate`](LeanVHDL/CircuitIR/Netlist/Generate.lean). The extractor
catalogues nets, follows connections, identifies top inputs and known
initial values, and lowers supported processes to gates. It orders the
gates by dependency and checks that every requested output is available.
Unbound components, unsupported state, conflicting drivers or a dependency
cycle can prevent extraction. The waiting workers require simulation.

[Port conversion lowering](LeanVHDL/CircuitIR/Netlist/PortConversions.lean)
works from the two selections saved at elaboration. Each selection retains
its bounds and its leaves in VHDL order. For an outward conversion the
child supplies the data, while the parent supplies the function's lexical
context. A temporary argument binds those wires and their selected subtype.
The [parity example](LeanVHDLTest/CircuitIR/Synthesis/PortConversions.lean#L23)
passes `q(7 downto 6)` to an unconstrained parameter and indexes it at
7 and 6. The result occupies just one wire.

An internal `inout` can have different driving and effective values.
The [catalogue](LeanVHDL/CircuitIR/Netlist/Catalog.lean) follows direct
input and bidirectional associations down from the converted formal.
Each affected lane gets a separate return wire. Assignments write the
driving wire, while expression and sensitivity reads use the effective
wire. An output driving that port still reads its own local value.

Both conversions belong to the parent. The outward path reads the child's
drive and writes the actual's drive. The inward path reads the actual's
effective value and supplies the child's return wire. A same-type direct
path can replace either function. The [linker](LeanVHDL/CircuitIR/Netlist/Links.lean)
exposes return wires as private inputs to retained children that need them.
An [example](LeanVHDLTest/CircuitIR/Synthesis/PortConversions.lean#L62)
drives `01`, produces `10` in the parent and returns `01` after reversing
the bits. A nested reader observes the return wire.

Conversion gates follow the source processes in the netlist's numbering.
The checked source design retains its original associations for simulation.
The common driver and schedule checks reject competing writers and
combinational cycles, including paths through a converter. External pins use the
[resolved model](#resolved-signals-and-bidirectional-pins) below.

[`Netlist.Checked`](LeanVHDL/CircuitIR/Netlist/Model.lean) carries a
successful validation result and evidence about links, gate ordering,
input lookup and read-only inputs. [Routing](LeanVHDL/CircuitIR/Netlist/Routing.lean)
assigns each net a slot and maps external inputs and constants to those
slots. [`Program.eval`](LeanVHDL/CircuitIR/Netlist/Evaluate.lean) visits
the gates in order, updating only each gate's target. It reads the final
outputs in flattened port order. This total Boolean function assumes defined
arithmetic. `Program.evalBits` checks the input string and uses partial bit
values so that a dynamic zero divisor can propagate X to the affected outputs.

A downstream model can use the same checked netlist and source metadata.
The VHDL simulator handles waits, transaction delays and delta cycles
directly from the elaborated design.

## Resolved signals and bidirectional pins

[Hardware.compile](LeanVHDL/CircuitIR/Hardware.lean) checks for external
`inout` pins and multiple sources on the same elaborated leaf before the
binary netlist can merge aliases. Each child driving a parent signal counts
as a source. Either condition selects the resolved extractor. Otherwise
binary extraction runs first. If that fails, a successful resolved
extraction can replace it only when the design explicitly releases a line
with `Z` in a driver or its initial state. The original binary diagnostic
survives other failures. A Lean caller can also request `Resolved.compile`
directly.

### Local drivers and effective values

1. [Layout](LeanVHDL/CircuitIR/Resolved/Layout.lean) assigns each scalar
   leaf a finite index using its object ID and ordinal path. This keeps
   identical declarations in two instances separate. The resolver is
   identified through the bound IEEE declaration.
2. [Process lowering](LeanVHDL/CircuitIR/Resolved/Processes.lean) keeps
   pending writes by local target. A later assignment in the same process
   replaces an earlier one on the affected lanes. Alternative paths merge
   through a conditional expression. A second process gets a distinct
   source ID even if its expression is identical.
3. [Extraction](LeanVHDL/CircuitIR/Resolved/Extract.lean) checks each
   process against the elaborator's driver inventory. A child output or
   bidirectional port contributes its local driving value once. A child
   reading an `inout` reads a separate return slot filled from the parent's
   effective value. A child reading its own `out` sees its local value.
   These paths prevent a resolved bus from feeding back into its own drivers.
4. An unresolved internal wire has exactly one driver. An IEEE resolved wire
   combines a list of drivers. A top-level pad also takes an optional external
   contribution. The IEEE resolver preserves a singleton unchanged. Adding
   an artificial `Z` to every list would change the result for a lone `-`.

### Converted connections and module boundaries

The [conversion adapter](LeanVHDL/CircuitIR/Resolved/Conversions.lean)
presents the driving and return slots as two directional views to the
[existing converter](LeanVHDL/CircuitIR/Netlist/PortConversions.lean).
The converter specializes a pure function in its caller's scope with the
selected bounds of its argument. Its unsimplified wiring and logic
operations become IEEE expressions. No Boolean optimization runs here.
A selector or word formula outside that structural subset fails extraction.

In the [converted pad example](LeanVHDLTest/CircuitIR/Resolved.lean) a
child drives `1010`. The outward conversion produces `0101`, which
resolves with the external `1100` to `X10X`. Only then does the inward
conversion reverse that value. The child samples `X01X`. Using the
outward value as the child's input would lose the contention.

[Hierarchy](LeanVHDL/CircuitIR/Netlist/Hierarchy.lean) assigns each original
scope its closest retained entity after resolving flattening and preservation
requests. The [resolved plan](LeanVHDL/CircuitIR/Resolved/Plan.lean) places
each input or readback equation in the caller and each local driving
equation with its declaration. The [linker](LeanVHDL/CircuitIR/Netlist/Modules.lean)
checks a single provider per computed value. For a shared bus, the
provider is the complete resolution equation. All of its individual drives
remain identifiable inside the equation.

### Evaluation and proof boundary

[Signal equations](LeanVHDL/CircuitIR/Resolved/Semantics.lean) specify
steady values given an interpretation, environment and stored contributions.
[Schedule validation](LeanVHDL/CircuitIR/Resolved/Schedule.lean) checks
complete coverage, unique source IDs per net and availability of every
instantaneous operand. A register supplies its stored contribution during
settling, so only combinational paths constrain this order. The vector
implementation agrees with a functional update at every index. Lean proves
that solving the equations and executing any checked order give the same
valuation. [Projection](LeanVHDL/CircuitIR/Resolved/Denotation.lean) hides
internal nets and proves uniqueness of the output bundle.

[Machine.step](LeanVHDL/CircuitIR/Resolved/Machine.lean) first settles
the inputs and old storage. All active edges read that snapshot. It then
stores the new contributions by target and source and settles again.
The first vector establishes clock levels. For comparisons, the
[GHDL testbench](LeanVHDLTest/Differential/Resolved.lean) lets an external
drive settle before changing the clock. Changing both simultaneously could
sample a previous drive because of the delta that propagates the assignment.

[Clock transitions](LeanVHDL/CircuitIR/Resolved/Transition.lean) relate
the prior and successor snapshots through two simultaneous systems of
equations and one register update. Lean proves equivalence to the
executable step, uniqueness of the successor and preservation of storage
at the first sample. The [expression proof](LeanVHDL/CircuitIR/Resolved/Optimize.lean)
establishes that each local simplification preserves IEEE evaluation.
Simplification never merges sources or deletes assignment stages.

[Verilog export](LeanVHDL/CircuitIR/Resolved/Verilog.lean) represents a
registered release with a data register and an output enable register.
On retained child modules, a bidirectional port has a drive output and
a readback input. An external pad keeps its `inout` direction. A drive
used exclusively for a direct wire connection attaches to the receiving
net itself. The exporter checks both ends before assigning them the same
local wire name. This matters when a driver releases the bus. Verilator
5.052 lost the second device's contribution through an intermediate
assignment, showing `0000` in place of `1100` after the handoff.

Extraction and Verilog emission still rely on tests. Verilator checks
binary observations in flat and hierarchical RTL. GHDL checks all nine
levels, including weak drives and contention. See the [API and limits](LeanVHDL/CircuitIR/Resolved/README.md)
and [initialization comparison](VHDL2008StandardVsGHDL.md#port-bounds-and-nested-generic-packages).

## Inferring logic and storage

[`generateMachine`](LeanVHDL/CircuitIR/Netlist/Generate.lean) is the common
extractor. The single-vector API calls it through `generate`, which rejects
any storage. This prevents a caller from accidentally supplying internal
state as extra input bits.

1. [Catalog](LeanVHDL/CircuitIR/Netlist/Catalog.lean) groups elaborated
   scalar signal leaves by their port connections. Process variables
   get private lanes in the same catalogue. INTEGER uses 32 signed bits.
   Each user enumeration uses a consistent code for literals, ports,
   comparisons, initializers, reset values and writes. Each group has one
   source and can have several names. A clock port on a child therefore
   resolves to the same net as its actual in the parent.
2. [Expressions](LeanVHDL/CircuitIR/Netlist/Expressions.lean) uses the
   enclosing instance and resolved declaration IDs. A vector is a list of
   scalar equations in source order. The leftmost bit has the highest
   numeric weight for both ascending and descending ranges. The
   [arithmetic operations](LeanVHDL/CircuitIR/Netlist/Bits.lean) visit the
   least significant bit first for carry propagation. Numeric operands
   extend according to their resolved type. A three-bit unsigned value
   is always less than the integer 8, even though 8 would wrap to zero
   in three-bit arithmetic.
3. [Assignments](LeanVHDL/CircuitIR/Netlist/Assignments.lean) starts a
   fresh frame for each process activation. A variable assignment replaces
   the local expression immediately. A signal assignment replaces a pending
   write on each selected leaf. Reading that signal still refers to its
   current net. Thus two consecutive assignments `q <= d;` and `r <= q;`
   capture the old Q in R. A static [FOR loop](LeanVHDL/CircuitIR/Netlist/Unroll.lean)
   passes the frame from one iteration to the next. Its parameter binding
   is local to the loop body and keyed by declaration identity.
4. Both arms of a branch start from the same incoming frame. A variable
   remains available after the join only when both branches define it.
   The join computes separate data and write-enable equations for every
   target bit. A preceding default assignment supplies the missing branch.
   With no default, a missing write or a direct self-assignment holds Q.
   Case alternatives use the same join after semantic coverage checking.
5. [Storage](LeanVHDL/CircuitIR/Netlist/Storage.lean) identifies clock edges
   and asynchronous reset arms before lowering the body. Under an edge,
   an incomplete write enables a flip-flop. Outside an edge it enables a
   transparent latch. A complete level-sensitive write yields a gate.
   The pass checks explicit sensitivity lists, clock identity, reset coverage
   and reset constants. A clocked bit omitted from the asynchronous arm
   receives an enable inhibited while reset is active. An enable conjoined
   with an edge test is lowered into the data arm. Multiple processes
   driving a single bit fail.
6. Each storage output becomes a private Q input to the combinational
   program. The input suffix follows cell order. Validation checks the
   resulting gate schedule and connections. A second dependency walk
   treats flip-flop outputs as available. If a cycle remains through latches
   with opposite levels of one external enable, the checker considers both
   phases. Each closed latch supplies its own Q independently of D. The
   remaining transparent paths must be acyclic in each phase. Unresolved
   cycles and excessive control splitting fail extraction.

[`Machine.runBits`](LeanVHDL/CircuitIR/Netlist/Machine.lean) drives only
the public prefix of the inputs. Each sample settles asynchronous resets
and transparent latches before sampling all active edges together. It then
settles again. The first sample establishes clock levels. The model assumes
stable binary inputs and separated clock and data changes. The structural
proofs on `Checked` apply to the combinational program. Storage inference,
sampling and printing are tested separately.

### Process variables and subprogram activations

The [persistence pass](LeanVHDL/CircuitIR/Netlist/Persistence.lean)
starts a process with a private read of each variable bit. A write to a
variable replaces that expression immediately. At the end of the body,
the pass follows dependencies from the pending signal writes back through
the variable updates. A bit read across activations needs storage. A bit
overwritten on every path before use disappears. All lanes of a live
enumeration stay together even when the last case arm is implicit.
A level-sensitive variable needs a transparent hold path. A variable
whose previous value depends on activation history alone cannot be
implemented as a combinational gate.

The [local variable pass](LeanVHDL/CircuitIR/Netlist/Temporaries.lean)
tracks a separate expression for each scalar leaf of a temporary. An empty
slot means the bit has no definition on at least one path to that statement.
A missing definition is different from a defined expression whose input
has an unknown value at power-up. Reading a missing subprogram-local bit fails extraction. A subprogram
has fresh locals at each invocation.
Reading only assigned bits is valid even while another slice is incomplete.

An array subscript is measured from the left bound in the declared
direction. In a multidimensional array each additional dimension contributes
its ordinal to the row-major offset. Each record field starts after all
the preceding fields' scalar leaves. Reading and writing use the same
selection rules. A slice assignment evaluates the complete right side
before replacing the selected slots, including when both sides overlap.

The [call pass](LeanVHDL/CircuitIR/Netlist/Calls.lean) looks up the body
corresponding to a resolved declaration. It binds the body's own formal
IDs and specializes unconstrained arrays at the call site. A fresh set of
local slots prevents a procedure's variable from shadowing or changing an
unrelated variable in the caller. An INOUT variable gets the caller's
value on entry. The compiler evaluates any output conversion in the
callee and uses the caller's entry indices for copyback. A signal formal
uses a positional view of the actual leaves with the formal's bounds.
An indexed assignment through that view changes the caller's pending writes. A later read still sees the
current signal value. A pure function cannot return pending writes.

The active body list rejects recursive expansion. The
[control-flow frame](LeanVHDL/CircuitIR/Netlist/Frame.lean) retains a
guarded snapshot when one branch returns early. Only live branches
execute the remaining statements, including later iterations of an
unrolled loop. Earlier returns have priority. Function paths must yield
the same width and all reachable paths must return.
The [processes fixture](LeanVHDLTest/CircuitIR/Synthesis.lean) uses three
declarations named `t`, a procedure that swaps two bits, and a variable
with ascending bounds 4 to 7. The test visits every four-bit input.

### Indexed memory and simultaneous reads

The [address decoder](LeanVHDL/CircuitIR/Netlist/Address.lean) recognizes
signed and unsigned conversions, integer objects, static offsets, reversed
address order and positive constant moduli on natural addresses. It checks that every possible
code is an array index and that the index subtype permits both endpoints.
For an array declared `3 downto 0`, address 1 selects ordinal 2. A read
multiplexes the current scalar leaves of the selected word. A write joins
the new pending data with each row's previous pending write under that
row's decode signal. This preserves the order of multiple assignments
without making a signal write visible prematurely.

The [bank regression](LeanVHDLTest/CircuitIR/Synthesis.lean) writes a
descending four-word array. On the active edge the registered output
captures the old word. After the clocked update the continuous output
shows the new word at the same address. The
[dual-port example](LeanVHDLTest/CircuitIR/Synthesis/Memory.lean) instead
writes a process variable. A following read sees the updated word immediately.
If both writes alias, the last executed assignment wins. A conditional
read can leave a registered output unchanged on a write.

[Memory inference](LeanVHDL/CircuitIR/Netlist/Banks.lean) groups the
ordered Q lanes of complete rectangular banks with a common clock.
`Machine.memories` exposes source bounds, words, enables and next values.
The Verilog backend emits register arrays with decoded lane writes and
preserves the original Q wires for the read logic. Ineligible banks retain
scalar cells. A table of constant read results becomes a `WordOp.lookup`
with the literal contents and one fewer test than rows. The last row is
the fallback after the address-domain check.

### Enumerated state

`Machine.stateRegisters` groups the physical lanes of each scalar state
register and pairs each literal with its stored bit pattern. Binary codes
are declaration positions. In one-hot mode the first literal asserts the
leftmost bit. Equality with a single literal can read just that lane.
The circuit assumes legal input codes. The controller and sequencer tests
run both encodings from initialization through resets and stalls. One uses
a separate next-state process. The other updates a process variable before
addressing memory.

### Word operations and optimization

[`WordSpec`](LeanVHDL/CircuitIR/Netlist/Word.lean) keeps operand widths
and literals alongside ordered input positions. Each nonliteral input
is itself a scalar equation. A word pin identifies the equation and
one of its pins, so the routing proof follows dependencies through
expressions such as `(a * b) / (b + 1)`. The
Verilog emitter extends both operands explicitly and shares one word
wire per equivalent operation in a module. It also reuses intermediate
gates with the same operator and ordered wire names. Signed REM follows Verilog's
remainder rule. For MOD the emitter adds the divisor to a nonzero
remainder when their signs differ.

The [barrel shifter](LeanVHDL/CircuitIR/Netlist/Bits.lean) tests each
magnitude bit and selects a displacement of the corresponding power
of two. For rotations it reduces each displacement modulo the vector
length. Negative operator counts reverse the direction. Large shifts
share a final fill stage. Dynamic integer conversions
are accepted only when the full source range fits the target subtype.

The [fixed-point pass](LeanVHDL/CircuitIR/Netlist/FixedPoint.lean) reuses the
IEEE package instance's format and policy functions. It aligns the binary
points for addition and comparison and keeps both operands' low-order
positions in a product. For a narrowing resize the retained least
significant bit, first discarded bit and remaining discarded bits determine
nearest-even rounding. High-bit overflow and rounding carry are handled
separately. The `quantizer` fixture checks both the default saturating
policy and an explicit wrapping and truncating conversion.

### Structural constraints

The [semantic analyzer](LeanVHDL/ResolvedCore/Semantic/Analyze.lean) checks
each attribute specification against its declared subtype. It records
the resolved attribute declaration, target declaration and value expression
for each covered target. This retains the original resolution of aliases,
`all` and `others`. The [preservation pass](LeanVHDL/CircuitIR/Netlist/Preserve.lean)
looks up those declarations and evaluates the expressions in the elaborated
object or instance scope. Instance labels use the parent's scope. Two
signals named `tap` in different architectures have different declaration
IDs. Two instances sharing a signal declaration still have different
elaborated object IDs.

An explicit process has its own instance. A concurrent assignment becomes
an implicit process inside its enclosing scope. The elaborator copies the
resolved label ID to `Process.statementLabel`, and validation checks it
against the original statement alongside the statement path. The pass
evaluates a label directive in each elaborated copy of that scope and
protects every target driven by the corresponding process. This also
covers unused labeled assignments and multi-bit targets.

Entity, architecture, component and instance-label directives protect the
selected scope and its descendants. Command paths select original instances
before flattening. A request to inline a protected entity is an error.
Protection applies to a whole scalar net when any of its aliases is marked.
A reverse dependency walk protects combinational drivers feeding a marked
signal. Register outputs form boundaries. Explicitly marked storage also
retains its data and enable logic.

Adjacent single-stage buffer and inverter assignments receive automatic
protection during optimization. This conservative rule recognizes a useful
subset of delay lines. It cannot infer timing intent for arbitrary VHDL
expressions. Use an explicit directive for every timing-sensitive module.
The exporter isolates protected driver expressions from the shared gate
cache and emits a `buf` primitive for a protected signal copy. Preservation
starts at the extracted equations. It does not impose delays on the
simulator or guarantee a particular physical implementation.

### Optimization order and proof boundaries

1. Check every source assignment and seed before pruning. This catches an
   explicit delay even in a branch whose result would be removed.
2. Resolve protection and select the surviving ports. Use the original
   global schedule for [constant propagation](LeanVHDL/CircuitIR/Netlist/Specialize.lean).
   The initial facts contain only unprotected literal connections. Each
   driver sees only earlier facts. A register initializer never becomes
   a constant fact. The next-state data and enables can use the completed
   combinational facts. No pass modifies a trigger or hoists a value
   across a clock edge.
3. Simplify the resulting formulas. Idempotent AND and OR are safe on
   unknown inputs. XOR of an unknown with itself must stay unknown. Word
   folding uses the evaluator's sign, width and division rules. A missing
   word result stays an operation. In particular a zero divisor does not
   become a literal zero.
4. During the same forward walk, [record reusable results](LeanVHDL/CircuitIR/Netlist/Sharing.lean)
   by retained module ID and checked input net IDs. Sort the two operands
   of a binary primitive. Keep all three mux inputs in order. A copy or
   duplicate gate records the earlier source, including its port metadata.
   Later reads in that module use this source before simplification, so a
   mux between two copies can collapse. The original target still gets a
   driver for retained ports and external readers. Protected drivers never
   enter the reuse tables or have their own reads rewritten. No storage
   element can stand in for another.
5. Start with retained ports, preserved nets and all storage dependencies,
   including clocks, resets and enables. Visit drivers in reverse order.
   For a live output add every input of its specialized expression.
   Prune the remaining combinational drivers and unused seeds without
   renumbering nets. Each retained module receives its own equations.
6. The emitter indexes primitive results by operator and local wire names.
   Commutative binary gates use sorted operand names, while muxes preserve
   selector and data order. A repeated output driver can connect to an
   earlier wire. Registers, memories and latches retain separate state.

[`Formula.sample_specialize`](LeanVHDL/CircuitIR/Netlist/Specialize.lean)
proves that substituting valid constant facts and simplifying preserves
sampling. [`Formula.sample_rewriteReads`](LeanVHDL/CircuitIR/Netlist/Sharing.lean)
covers substitutions that preserve each pin's value, including unknowns.
[`Formula.sample_binary_comm`](LeanVHDL/CircuitIR/Netlist/Optimize.lean)
justifies sorting binary operands on the same three-valued model.
[`Optimization.prune_eq`](LeanVHDL/CircuitIR/Netlist/Liveness.lean)
proves agreement on all live pins after filtering a schedule, assuming the
live set contains the dependencies of every live driver. The results are
conditional on these invariants. End-to-end testing covers fact generation,
live-set construction, sharing and emitted Verilog. The [partial-input
test](LeanVHDLTest/CircuitIR/Synthesis/Partial.lean) restores dependency
order after partitioning and compares retained wires, ports, storage
data and enables against the original schedule in both layouts.

[`Formula.sample_simplify`](LeanVHDL/CircuitIR/Netlist/Optimize.lean)
proves local simplification preserves the sampled result on every pin
assignment, including unknown inputs. The clock, reset and latch code takes an
equation evaluator as an argument. [`Machine.runOptimized_eq`](LeanVHDL/CircuitIR/Netlist/Machine.lean)
uses function extensionality to substitute the equal evaluator throughout
the run. It covers every finite input sequence, including malformed inputs.
It does not prove a correspondence between two arbitrary state encodings.

## Exporting the checked network

The [Verilog exporter](LeanVHDL/CircuitIR/Netlist/Verilog.lean) uses the same
elaboration and extraction stages. Top-level generic associations enter the
index before elaboration. The exporter checks every retained source assignment,
including branches with identical data and different delays. Otherwise a
folded expression could hide a timing annotation. An undriven initial value
can seed the evaluator but cannot supply a hardware driver.

With hierarchy enabled, [the partitioner](LeanVHDL/CircuitIR/Netlist/Hierarchy.lean)
resolves the selected instance paths against the original elaboration.
An entity bound through a component uses the component label. The synthetic
`$entity` step is hidden. In a parent-first pass, every entity, process,
block and generate scope receives its closest retained entity as owner.
Removing a boundary promotes the remaining children to that owner. A
nonempty selection implies hierarchical export. The root always survives.

A process supplies its own scope. An implicit assignment generated for
an input expression uses the actual's scope instead. A constant actual
also belongs to the caller. For example, `port map (not x(i), '1', y(i))`
puts both the inverter and the constant driver in the enclosing module.
The child receives two input wires. Grouping by the formal's owner here
would put drivers on the wrong side of the interface.

The [interface pass](LeanVHDL/CircuitIR/Netlist/Interface.lean) indexes
every net view by object identity and ordinal path. It visits the retained
entity's declared ports, including unused ports, in source order. The
last single-bit array dimension keeps its bounds. A record contributes
named field ports. Each actual is connected left to right, regardless of
its index direction. A direct formal read also retains its object and
selection. If `d` and `mask` are both wired to `x(2)`, the child can still
emit `d and mask` and share its definition with an untied instance.

A package signal can cross instances outside a port map. The
[connection pass](LeanVHDL/CircuitIR/Netlist/Links.lean) walks from the
driver and reader to their least common retained ancestor. It adds private
outputs on the driving side and inputs on the reading side wherever an
existing port does not already carry that net. The ancestor connects
the two sides. No extra top-level port is needed.

The [module emitter](LeanVHDL/CircuitIR/Netlist/Modules.lean) visits
children before parents. For each module it checks that input ports,
child outputs and local drivers supply every read, including clock,
reset and enable pins. Duplicate drivers fail export. The emitter
declares local wires before assignments, which lets it restore source
order even when external dependencies changed the global schedule.
Module reuse compares the entity, architecture, evaluated generic values
and complete local definition, including port bounds, initializers,
child specializations and connections. Global instance numbers stay
out of the rendered definition. Reusing the definition creates a fresh
copy of its storage at each instantiation.

The exporter names wires by checked net identity. A child port and its actual
share a wire even if their identifiers differ. Selecting names by spelling
would also risk connecting unrelated objects in different instances.
The [netlist tests](LeanVHDLTest/CircuitIR/Verilog.lean) exercise port order,
flattened selections, primitive polarity and diagnostics. The evidence on
`Netlist.Checked` covers the network before printing. Correctness of the
emitted Verilog requires separate checks. The
[synthesis comparison](LeanVHDLTest/Differential/Synthesis.lean) checks that
the Lean and CLI entry points produce identical Verilog bytes. Verilator
executes those bytes. The harness compares its settled outputs with GHDL,
LeanVHDL simulation and the extracted machine on the same samples.

## From checked equations to an interactive netlist

[`LeanVHDL.netlist`](LeanVHDL/Evaluate.lean) resolves the top and the
source list once. [Hardware.compile](LeanVHDL/CircuitIR/Hardware.lean)
selects the same representation as Verilog export. For binary designs,
[`Verilog.plan`](LeanVHDL/CircuitIR/Netlist/Verilog.lean)
validates delays and constant sources before applying preservation
constraints and the requested flattening policy. The viewer defaults to
retained hierarchy. Both versions use the same boundaries and show the
automatic stage protection that optimization would apply.

The [binary graph builder](LeanVHDL/CircuitIR/Netlist/Schematic/Build.lean) runs
the optimization pass once and compares drivers by checked target number.
It compares data and enables for storage. It then routes package links
separately because an unused connection may disappear after pruning.
A separate sheet represents every retained instance, even when Verilog
reuses a module definition. Each child symbol carries an instance number.
The parent pointer skips flattened instances.

[Equation expansion](LeanVHDL/CircuitIR/Netlist/Schematic/Equations.lean)
allocates temporary numbers above the highest checked net for nested
operators. Those numbers belong to a single sheet and version. The
root of each equation still drives its original net. A RAM groups the
same state bits as the backend and exposes their individual data and
enable pins. Clocks and reset polarities come from the storage trigger.
A word symbol represents a particular result bit. The emitter can share
arithmetic and nested expressions further when generating Verilog.

[Resolved schematics](LeanVHDL/CircuitIR/Netlist/Schematic/Resolved.lean)
give each contribution a distinct terminal on a `RESOLVE` symbol. A pad
also has an external input. The output drives every local reader, including
the visible pad terminal. The shared sheet builder adds instance links
and checks terminal identities for both versions of the circuit.

[Connection checking](LeanVHDL/CircuitIR/Netlist/Schematic/Model.lean)
indexes all drivers before resolving any consumer, so feedback to a
register is independent of drawing order. If input formals share an
actual, the source object and its ordinal selection distinguish the
two terminals. Missing and competing drivers fail construction.
[Layout](LeanVHDL/Widgets/Netlist/Layout.lean) ranks ready nodes and
cuts a feedback path at a module or state boundary when necessary.
Return tracks still connect the original pins. These columns describe
drawing positions only. They imply no time, clock or delta ordering.

The [Infoview session](LeanVHDL/Widgets/Netlist/Session.lean) retains the
diagram and source documents in compilation order. A module request uses
a server reference, instance ID and version. The client receives the SVG
and inspector metadata for that sheet. Gate targets use assignment spans,
ports use individual declaration identifiers, and source positions use
the same UTF-16 conversion as waveforms. The browser follows fan-in and
fan-out with a visited set to terminate on cycles. Saving renders the
requested graph again on the server, escapes user text and creates an
exclusive file under the containing Lean document's directory.

## What the checks establish

There are three different kinds of evidence in this pipeline.

1. **Lean types and proofs.** Distinct ID types prevent passing an object
   ID where a process ID is required. `CheckedLibrary.wellTyped`,
   `CheckedProgram.wellTyped` and `CheckedDesign.wellFormed` record success
   of their respective validators. The netlist also carries the structural
   properties above. A successful validator establishes the conditions that
   validator checks. It cannot establish that a missing rule was enforced.
2. **Executable checks.** Resolution must find a compatible declaration.
   Elaboration must find the right instance and legal sources. Simulation
   checks value constraints, selected positions, copy-back destinations,
   wait legality and execution limits as those operations occur. A test
   that never enters a branch may never exercise its runtime checks.
3. **Regression evidence.** The suites compare observable values, ordered
   events, diagnostics and internal structures. Some tests also mutate
   accepted structures and require the validators to reject them. There
   is no end-to-end proof that every accepted VHDL-2008 design has the
   language-defined behavior at every simulation instant.

### Where to look when a result is wrong

| Symptom or risk | First check | Regression suite |
| --- | --- | --- |
| A later declaration hides an earlier use | Scope, visibility point, imports and overload candidates | [Names](LeanVHDLTest/ResolvedCore/Names.lean) |
| The right name has the wrong type or bounds | Nominal type IDs, subtypes and corrupted library entries | [Semantic](LeanVHDLTest/ResolvedCore/Semantic.lean) |
| A function reads a forbidden outer object or a wait slips through a call | Body owner, purity and suspension analysis | [Behavior](LeanVHDLTest/ResolvedCore/Behavior.lean) |
| Two instances share a value or a generate selects the wrong constant | Lexical parent, process owner, object IDs and per-instance subtypes | [Concurrent](LeanVHDLTest/ResolvedCore/Concurrent.lean) |
| A variable resets on wake-up or an early return drops a write | `locals`, `rest`, the nearest `endCall` and saved destinations | [Sequential](LeanVHDLTest/Simulation/Sequential.lean), especially `suspendedCall`, `loops`, `vectors`, `lexicalScope` and `diagnostics` |
| A parent output lags by a delta or reads the wrong vector element | Port routes, source counts and left-to-right leaf positions | [Clocked](LeanVHDLTest/Simulation/Clocked.lean) |
| A pulse disappears or an assignment cancels another source's transaction | Driver index, projection cutoff and already committed values | [Delay](LeanVHDLTest/Simulation/Delay.lean) |
| A process wakes twice or misses an attribute expiry | Event versus activity, deadlines and postponed readiness | [Scheduling](LeanVHDLTest/Simulation/Scheduling.lean) |
| File simulation and embedded simulation disagree | Input order, selected top, time and severity limits, source offsets and exit policy | [Command line](LeanVHDLTest/Simulation/CommandLine.lean) |
| A correct trace looks wrong in the Infoview | Sparse events, visible instants, units and source mapping | [Viewer](LeanVHDLTest/Simulation/Viewer.lean) |
| Combinational evaluation accepts an unsupported circuit | Dependency order, drivers, aliases and available outputs | [Netlist](LeanVHDLTest/CircuitIR/Netlist.lean) |

For a change to scope or suspension, start with the smallest design that
distinguishes the possible outcomes. Give two instances different input
histories. Observe both just before a wait, while suspended and after
resumption. Check the caller and formal separately, then check the time
**and delta** of the resulting signal change. Equal final values alone
can hide an incorrect wake-up or an extra cycle.

Run [the native suites](ImplementationNotes.md#building-and-testing) with
`lake test`. The two Lean blocks in this guide are a separate inspection
example. From the repository root, after `lake build`, check them together
with the following command.

```sh
sed -n '/^```lean$/,/^```$/p' CompilationPipeline.md | sed '/^```/d' | lake env lean --stdin
```

Compare the printed signal table and four local bindings to the
[predicted trace](#predict-the-trace) and [suspended values](#inspect-the-suspended-values).
For questions about reference simulator behavior, keep the expected language
rule, observed output and project decision together in the
[comparison record](VHDL2008StandardVsGHDL.md).
