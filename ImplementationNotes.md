<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# LeanVHDL implementation notes

LeanVHDL has two execution paths. Combinational evaluation applies a binary
input vector to a compiled netlist. Timed simulation runs a testbench and
records the changes to each signal. Both paths start with the same VHDL
syntax and use Lean for analysis, elaboration and execution.

See the [quick start](README.md) for setup and runnable examples.
The [compilation pipeline](CompilationPipeline.md) follows two instances
of a process from name resolution through a suspended procedure call and
the signal updates on return. It explains how to inspect local values and
which invariants the compiler and simulator check. The
[VHDL-2008 and GHDL comparison](VHDL2008StandardVsGHDL.md) records decisions
where a reference run differs from our implementation. The
[test reports](tests/README.md) list the observations for each suite.

[ProofWidgets](lakefile.toml) is the only external Lake dependency. The
project enables Lean’s built-in extra linters through `weak.linter.extra`.
Use `lake --wfail build` and `lake --wfail test` to treat warnings as errors.

## Documentation in embedded VHDL

With `import LeanVHDL`, the Lean extension for VS Code shows a declaration and
its `--!` documentation on hover. Press F12 on an identifier to jump to the
declaration. This works in `vhdl … where` blocks and `[vhdl| … |]` design
quotations. A named block also makes its interface available to importing
Lean modules.

```vhdl
entity bridge is
  port (
    --! The rising edge transfers a byte.
    clk : in bit;
    ready : out boolean --! The sink can accept another byte.
  );
end entity;
```

A group of consecutive `--!` lines belongs to the declaration immediately
below it. A blank line ends the group. On a port, generic or parameter, a
trailing `--!` on the declaration line also works. A preceding description
takes precedence. Names in the same declaration share the description.
Give each port a separate declaration to document it individually.
The markers are ordinary VHDL comments.

Hover over a reserved word such as `entity` or `after` for its role in the
statement. The editor uses [language help](LeanVHDL/Editor/LanguageHelp.lean)
for common predefined names only when the name resolves to `STD.STANDARD`.
For example, a local constant named `now` keeps its own documentation while
`std.standard.now` describes the simulation clock.

On `work.fifo_chain`, both `work` and `fifo_chain` show the entity documentation
and support F12. The `work` hover also explains the working library. When the
unit cannot be identified uniquely, `work` gives library help without a jump.

In [Pause.lean](LeanVHDLTest/Examples/LeanFiles/AsyncFIFO/Pause.lean), the
first `link_clk` in `link_clk => link_clk` leads to the formal port in
[Chain.lean](LeanVHDLTest/Examples/LeanFiles/AsyncFIFO/Chain.lean). The second
leads to the clock signal in the testbench. If two imported designs export the
same entity name, the editor leaves the formal unresolved. Explicit simulation
imports still determine which designs run. External `#include_vhdl` files,
computed trees and string literals have no embedded token links.

The editor tests send hover and definition requests to Lean's language server.
They check the target files and the exact ranges of the names, including a
UTF-16 column after a non-BMP character.

```sh
LEAN_NUM_THREADS=2 lake --wfail build LeanVHDLTest.Frontend.Editor \
  LeanVHDLTest.Examples.LeanFiles.AsyncFIFO.Pause \
  LeanVHDLTest.Examples.LeanFiles.Sequential.ALU.Bench
LEAN_NUM_THREADS=2 lake env python3 tools/test_editor.py
```

## From source to a checked design

1. The [frontend](LeanVHDL/VHDLFrontEnd) lexes and parses a design into a
   `VHDLFrontEnd.CST.Tree`. A named `vhdl … where` block, a `[vhdl| … |]`
   quotation and `#include_vhdl` all produce this representation.
2. The [resolved core](LeanVHDL/ResolvedCore/README.md) resolves names and
   overloads, checks expression types and represents sequential statements.
3. [Concurrent elaboration](LeanVHDL/ResolvedCore/Semantic/Concurrent/README.md)
   selects a top entity and builds the instance hierarchy, signal connections,
   processes and drivers. `ResolvedCore.Semantic.Concurrent.elaborateFiles`
   returns a checked design for supported constructs.

The [standard library](LeanVHDL/Standard/README.md) includes the VHDL-2008
[STD](LeanVHDL/Standard/VHDL2008/STD) and [IEEE](LeanVHDL/Standard/VHDL2008/IEEE)
sources as Lean quotations, together with Lean implementations of the supported
operations. Import `LeanVHDL.Standard.Sources` to access the quoted designs
directly. Parsing and indexing a package does not imply that every operation
in its body can run in the simulator.

### Checking the embedded STANDARD

The editor commands, `LeanVHDL.trace` and CLI now use the embedded
`STD.STANDARD` declaration automatically. The implementation supplies
the four scalar BIT and BOOLEAN edge signatures absent from the snapshot.
`NOW` reads physical simulation time in femtoseconds and stays constant
through delta cycles. A declaration with the same spelling in a user
scope is resolved normally.

To inspect a particular set of library units, pass `Standard.STD.standard`
in library `std` alongside the design to `indexStandardFiles`. Then call
`Semantic.analyzeIndex` to inspect the typed library, or
`Semantic.Concurrent.elaborateIndex` followed by `Simulation.run` to run it.
See the [source example](LeanVHDL/Standard/README.md#indexing-the-quoted-standard-package)
and the [clock regression](LeanVHDLTest/Standard/Bootstrap.lean).

The embedded snapshot declares a signed 32-bit INTEGER and a signed 64-bit
TIME in femtoseconds. The native suite checks their bounds, the finite binary64
limits of REAL, the index subtypes of STRING and BIT_VECTOR,
and all eight unit scales. The [standard library guide](LeanVHDL/Standard/README.md)
identifies the operations implemented in Lean and those running quoted
VHDL bodies. The [resolution test](LeanVHDLTest/Simulation/Declarations.lean#L244)
checks `STD.ENV.RESOLUTION_LIMIT` in an initializer and two timed waits.
It returns 1 fs, the smallest step in the scheduler. Changing the waveform
unit affects only the display.

### Files during elaboration

`Simulation.runFiles`, `LeanVHDL.trace` and the CLI pass file contents and
standard input to the elaborator. A constant initializer and a process
using the same file share its cursor. Each run gets a fresh copy of the
supplied records. VHDL external names refer to the in-memory file store.

When using `Semantic.Concurrent.elaborateFiles` directly, pass
`{fileInputs := some limits.fileInputs, maxLineLength := limits.maxLineLength}`
as the elaboration limits, where `limits` has type `Simulation.Limits`.
Use `some {}` to allow a declaration to create files with no initial input.
Omitting `fileInputs` defers file setup to `Simulation.run`. That option
works when declaration evaluation needs no file access. Elaborate again
to change records that a declaration has already consumed.

### TEXTIO streams

Open the [accumulator example](LeanVHDLTest/Examples/LeanFiles/Verification/TextIO.lean)
and change the list in `#trace_vhdl source (inputLines := ["12", "oops", "-5", "3"])`.
Each item supplies one record to `STD.TEXTIO.INPUT`. The running total
stays at 12 during the invalid sample, then changes to 7 and 10. The
Infoview shows the records written to `OUTPUT` below the waveforms.

In a Lean program, call `LeanVHDL.trace source (limits := {inputLines := ["12", "3"]})`
and inspect `trace.outputLines` on success. Both the terminal and JSON
preserve empty records and field padding. In the CLI, supply a UTF-8 text
file with `--input samples.txt`. The default stream is empty. VHDL source
cannot open arbitrary paths. Records contain CHARACTER values in the
range 0–255 without line endings. `Simulation.Limits.maxLineLength`
defaults to 1,048,576 characters per record, including padding.

The complete [TEXTIO declaration](LeanVHDL/Standard/VHDL2008/STD/TextIO.lean)
supplies names, overloads and defaults. The simulator executes these
operations [in Lean](LeanVHDL/Simulation/TextIO/Compile.lean).

| Operation | Behavior |
| --- | --- |
| `ENDFILE`, `READLINE` | Test for exhaustion or consume one input record. A read past EOF reports the call site. |
| `READ`, `WRITE` | Convert BIT, BIT_VECTOR, BOOLEAN, CHARACTER, INTEGER, REAL, STRING and TIME. Use GOOD to recover from malformed fields. Without GOOD a failed conversion raises a failure assertion. |
| `BREAD`, `OREAD`, `HREAD` and corresponding writes | Read or format vectors in binary, octal and hexadecimal. All three reads allow single underscores between digits. |
| `SREAD`, `SWRITE`, `JUSTIFY` | Read a token into a fixed-length string, append a string, or pad a field. FIELD specifies a minimum width. |
| `WRITELINE`, `TEE` | Commit the buffer and clear it. With OUTPUT as both TEE destinations the text is written twice before the two line endings. |

With `ieee.std_logic_1164.all` in scope, READ and WRITE also accept logic
scalars and vectors. BREAD, OREAD and HREAD and their writes support logic
vectors. Binary fields preserve all nine states. Whole octal or hex groups
can represent X and Z.

After a failed read, check GOOD before inspecting VALUE. STD.TEXTIO leaves
the unread line unchanged. The IEEE overloads consume characters through
the offending character and report severity `error` if GOOD is omitted.
The [embedded TEXTIO package](LeanVHDL/Standard/VHDL2008/STD/TextIO.lean#L170)
provides both DIGITS and FORMAT overloads for REAL. The
[formatted WRITE tests](LeanVHDLTest/Simulation/ScalarText.lean) exercise
positional and named FORMAT arguments.

A `LINE` is an access value. An assignment such as `copy := row` shares
the designated string. A TEXTIO operation that replaces the string can
invalidate the old reference. The
[conversion routines](LeanVHDL/Standard/TextFields.lean) read a
decimal field exactly before rounding to binary64. Default REAL formatting
uses up to 17 significant digits to reproduce the stored value. The
[REAL comparison](VHDL2008StandardVsGHDL.md#textio-and-real-arithmetic)
shows why `0.1 + 0.2` and `0.3` produce different output. Time formatting stops at the last
decimal place representable as a whole number of femtoseconds.

INTEGER and REAL input accepts decimal and based literals, digit separators
and exponents. REAL requires a point. TIME accepts a unit by itself or a
coefficient separated from the unit by whitespace. For example, `0.01 ns`
gives 10 ps, `fs` gives 1 fs and `2ns` fails. With GOOD, an unsuccessful
read leaves the entire line available for retry. The tests check the
[unread suffix](VHDL2008StandardVsGHDL.md#textio-input) as well as the value.

### Named files, access types and shared variables

Open the [scoreboard](LeanVHDLTest/Examples/LeanFiles/Verification/Scoreboard.lean)
to see two processes share a counter. The producer reads 4, −1 and 5
from `samples.txt`. Half a nanosecond after each update, the monitor
records 4, 3 and 8 in `totals.txt` and on the waveform.

```lean
import LeanVHDLTest.Examples.LeanFiles.Verification.Scoreboard

open LeanVHDL LeanVHDLTest.Examples

#trace_vhdl Scoreboard.source (files := Scoreboard.samples)

#eval do
  let trace ← LeanVHDL.trace Scoreboard.source (limits := {files := Scoreboard.samples})
  trace.textFile "totals.txt"
```

Each run has its own files. Pass a list of name and record pairs to
`Simulation.Files.ofText` for TEXT. For other file types, `Limits.files`
takes an array of semantic values per name. The final images are in
`Trace.files`. A name in a VHDL design cannot select a host path.
The CLI reads or creates host TEXT files only through explicit mappings.
A typed file has no portable host binary encoding in this implementation.

| Operation | Behavior |
| --- | --- |
| `FILE_OPEN` | Opens for reading by default. Write mode truncates. Append mode keeps existing records. The status overload leaves an existing connection intact on failure. |
| `READ` | Transfers an element. For an unconstrained array the third argument receives its original length. A short transfer leaves the tail of the target alone. |
| `WRITE`, `FLUSH` | Writes commit immediately. Both require a writable file. |
| `ENDFILE`, `FILE_CLOSE` | A writable file always reports end of file. Closing a closed object has no effect. |

For examples of recursive records, constrained access values, protected
method calls and illegal shared declarations, see the
[storage tests](LeanVHDLTest/Simulation/Storage.lean). The
[compilation pipeline](CompilationPipeline.md#access-values-files-and-protected-state)
explains where each kind of object lives.

### Including an existing VHDL file

Use `#include_vhdl counter.vhdl` to define `counter` in the current Lean
namespace. The file is read relative to the enclosing Lean module. The result
is a `CST.Tree`, just like a `vhdl counter where` block. The command preserves
all design units in the file. Selecting a top entity is a separate step.

Quote paths containing directories or spaces. Use `as` to choose a different
Lean name. For example, in a Lean file at the project root you can evaluate
the [half adder](LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl) with both inputs high.

```lean
import LeanVHDL

#include_vhdl "LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl" as dut

#eval_vhdl dut "11"
```

This prints `01`. The include command embeds the design at elaboration
time. For incremental builds, declare the external file as an `input_file`
and add it to the importing library’s `needs` in `lakefile.toml`. See
[the test library configuration](lakefile.toml) for an example.

## Protected designs

Ordinary Lean quotations preserve plaintext, including code between
`protect begin` and `protect end`. Anyone who can read the Lean source or
its compiled definition can read that code. The CLI and Infoview refuse
encrypted input. The following APIs are for a trusted host that controls
the provider and the process executing Lean.

- [`VHDLFrontEnd.scanDirectives`](LeanVHDL/VHDLFrontEnd/Lexer.lean) lists
  vendor instructions, author requests and validated encrypted envelopes.
  Use it to inspect public metadata without constructing a circuit.
- [`VHDLFrontEnd.Protect.encrypt`](LeanVHDL/VHDLFrontEnd/Protect/Author.lean)
  takes a service and a source string. The service receives UTF-8 bytes,
  including the newline before END. It supplies encryption, fresh IVs,
  key selection, session keys and any requested signature. LeanVHDL
  handles base64 or historical uuencode and checks the resulting envelope.
- [`Simulation.runProtected`](LeanVHDL/Simulation/Protected.lean) takes an
  authorized decryption service, source strings and a top. The service must
  refuse unavailable or forbidden keys, unsupported methods and invalid
  signatures. It must verify the plaintext before returning it. The host
  can also supply `acquire`, a registry mapping a license request to its
  integer result and release action. Missing registrations deny access.
  The source cannot select a host library to load. Decryption licenses are
  released before runtime licenses are acquired. Exceptions release previous
  grants. Execution yields `completed`, `failed` or `unavailable`.

The core has no default provider, keys or license server. The host can
use the [optional OpenSSL provider](#optional-openssl-provider) or supply
its own. The host must protect its logs, memory and callbacks. The runner
accepts eight nested layers. It exposes no viewport data to the debugger.

A [viewport](LeanVHDL/Simulation/Viewport.lean) can restrict reads or writes
by VHDL outside the envelope. For example, `bench:rtl.sample` names the
object `sample` in architecture `rtl` of `bench`. With access `R` an ordinary
assertion outside the envelope may read it. With `W` a direct assignment
can update it, but `sample <= sample;` also reads it and fails the check.
The [access check](LeanVHDL/Simulation/Viewport/Access.lean) uses resolved
declarations, including aliases, procedure modes and port directions.
A local variable named `sample` does not inherit a signal's permissions.
The [hierarchy builder](LeanVHDL/ResolvedCore/Semantic/Concurrent/External.lean)
checks an external name when it binds the reference to an actual object.
This also covers references in initializers before hierarchy construction
finishes. See [the audit](tests/ConformanceAudit.md#limits) for the limits
of the interoperability tests.

Run `lake exe frontend_tests` to check [the public fixtures](LeanVHDLTest/Frontend/Directives.lean).
The test provider recognizes a fixed OpenSSL test vector. These tests exercise
the provider interface and denial paths. They cannot validate the security
of a deployed service.

### Optional OpenSSL provider

[`tools/protect/OpenSSL.lean`](tools/protect/OpenSSL.lean) connects a host
profile to the author and simulator APIs. The
[bindings](tools/protect/evp.c) call OpenSSL 3
[EVP encryption](https://docs.openssl.org/3.0/man3/EVP_EncryptInit/),
[public-key operations](https://docs.openssl.org/3.0/man3/EVP_PKEY_encrypt/)
and [signature verification](https://docs.openssl.org/3.0/man3/EVP_DigestSignInit/).
The profile selects the method and key material independently of the source.
Use one profile for the author and one for the receiver. Give the author
the recipient's public key and its own signing key. Give the receiver its
private key and the author's verification key. No design file may supply
key bytes, paths, libraries or commands.

Run `LEAN_NUM_THREADS=2 tools/protect/test.sh` from the project root on
macOS or Linux with a C compiler, pkg-config, OpenSSL 3 development files
and the `openssl` command. The script builds the optional module under
`.lake/protect` and loads it only into the integration test process.
[The tests](tools/protect/Test.lean) use short-lived RSA keys in private
temporary directories. The fixed AES input has an all-zero test key and IV
bytes 0 through 15. It was generated independently of the EVP binding.

| Host selection | Behavior |
| --- | --- |
| `Profile.mode` | A direct symmetric key, or a fresh data key with one encrypted copy per configured recipient. The author requests one `key_block` per recipient. |
| Cipher | AES-CBC with 128, 192 or 256 bits. CBC blocks start with the IV and use EVP padding. Session keys can also be wrapped with RSAES-OAEP. |
| `Profile.signer` | An RSA key and pinned digest. Request `digest_block` in the source. SHA-256 is an additional method. The receiver refuses a missing or unexpected signature. |
| `Profile.allowUnsigned` | False by default. Allow unsigned input only with no signer configured. Unsigned CBC has no signature protecting the plaintext. |
| `Profile.legacy` | False by default. Explicit interoperability mode for the [historical methods in §24.1.3](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=452). DES-CBC requires OpenSSL's [legacy provider](https://docs.openssl.org/3.0/man7/OSSL_PROVIDER-legacy/). The host can also enable SHA-1 or MD5 signatures in this mode. |

The provider runs in the trusted host process. Lean byte arrays can remain
in memory after use. This example does not isolate a user who controls the
host process or guarantee key erasure. It is intended for local interoperability
checks with authorized designs. No key distribution, secure storage or vendor
license integration is included.

## Combinational evaluation

[`LeanVHDL.evaluate`](LeanVHDL/Evaluate.lean) returns an `Except String String`.
The `#eval_vhdl` command displays that result. The
[circuit IR](LeanVHDL/CircuitIR/README.md) selects a binary netlist or
resolved signal equations. CircleanN imports the checked binary netlist
to define physical timing contracts and prove circuit properties.
For repeated binary evaluations, compile once with `CircuitIR.Netlist.compileSources`
and call `program.evalBits` for each input vector.

Try the [half adder](LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl) with both inputs high.

```sh
lake exe leanvhdl eval half_adder 11 LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl
```

The result is `01` because the sum is low and the carry is high.
Use `leanvhdl eval TOP BITS FILE [FILE ...]` with the files in analysis order.
The command analyzes the files in their [working libraries](#logical-libraries-on-the-command-line),
elaborates the top and prints the settled outputs in flattened port order. Binary designs take `0` or `1` per input. Pass
`''` for a design without inputs.

This command evaluates combinational circuits. It does not schedule
events, execute clocked testbenches or produce waveforms. Errors go to
standard error and return a nonzero exit status.

## Resolved circuits

The [transceiver walkthrough](LeanVHDL/CircuitIR/Resolved/README.md)
shows how to drive a bus from Lean, read back its resolved value and
sample it on a clock edge. Each external `inout` pin takes an input
contribution and returns an output level. For the
[shared pad](LeanVHDLTest/CircuitIR/Resolved.lean), `#eval_vhdl sharedPad "0111Z"`
returns `XX`. The two enabled drivers disagree, so the pad and the separate
readback both report contention. With `"0000Z"` all three drivers release
the line and the result is `ZZ`.

Use `CircuitIR.Resolved.compile` and `Machine.run` for clocked histories.
Open [Pair.lean](LeanVHDLTest/Examples/LeanFiles/SharedBus/Pair.lean) for
both schematic views and hierarchical Verilog. Each child has separate
drive and readback pins. The parent resolves the bus. At the top level
an external bidirectional pin remains a single Verilog `inout`.

Use `(optimize := true)` to simplify expressions within each drive.
This preserves assignment stages and driver identities. The [clock
transition proofs](LeanVHDL/CircuitIR/Resolved/Transition.lean) cover
a stable sample before and after all registers update together.

Run `lake exe netlist_tests` for the native checks. Run
`lake exe ghdl_tests resolved` with GHDL, Verilator and a C++ compiler for
the [external comparisons](LeanVHDLTest/Differential/Resolved.lean).
The [hierarchy run record](tests/runs/resolved-hierarchy.json) separates
nine-level GHDL checks from binary output samples of the exported Verilog.
The resolved comparison includes every triple of IEEE levels on a pad and
every pair of levels on a two-bit bus with opposing drives and a nested
reader. These exhaustive sweeps apply to those particular circuits.
It supersedes the [initial flat export run](tests/runs/resolved-circuits.json).
The [converted pad comparison](VHDL2008StandardVsGHDL.md#port-bounds-and-nested-generic-packages)
keeps the initial disagreement visible in the command output.

## Inspecting a netlist in Infoview

Open [FullAdder.lean](LeanVHDLTest/Examples/LeanFiles/FullAdder.lean).
The first command keeps both half adders. The second shows the same
circuit with the hierarchy flattened.

```lean
#netlist_vhdl source (imports := [HalfAdder.source])

#netlist_vhdl source (imports := [HalfAdder.source]) (hierarchical := false)
```

- Double-click an instance, or select it and click **Open module**.
  **↑ Parent** moves up one level. The module selector jumps to any
  retained instance, including the top.
- Hover over a child pin to see its direction, formal name, actual
  connection and wire number. Clicking a wire lets you select its driver
  or load. **Fan-in** and **Fan-out** follow connections within the
  current sheet, including feedback. Select a child to explore its internals.
- Drag to pan, scroll to zoom, or use **Fit**. Search by name and press
  Enter to center the first result. **Source** opens the corresponding
  declaration or assignment when Lean knows its location. For imported
  designs, use a literal list of named quotations in `imports` to retain
  those links. Computed syntax trees can lack location metadata.
- **Original** shows removed equations and marks rewritten drivers.
  **Optimized** displays the surviving logic. The equation counts cover
  all instances. Symbol and wire counts refer to the current sheet.
  A single equation can contain multiple primitive symbols.
- **Save SVG** writes the complete selected sheet in its current version
  beside the Lean document. The filename field accepts a stem. Existing
  files are protected. Zoom, pan and temporary selections have no effect
  on the file.

In [DelayLine.lean](LeanVHDLTest/Examples/LeanFiles/DelayLine.lean),
open `u_line` and follow the two inverters and buffer. The KEEP labels
show the structural protection applied during optimization. Compare
`u_pair` with `u_plain`. Both receive the same input. Only the marked
instance keeps the nested inversions after optimization.

The command accepts `top`, `imports`, `genericMap`, `encoding`, `flatten`
and `dontTouch` like `#synth_vhdl`. Hierarchy is visible by default.
`(optimize := true)` selects the initial view. In headless Lean the
command reports the selected equations. Use `LeanVHDL.netlist` for both
graphs and `LeanVHDL.Widgets.Netlist.renderSvg` for one sheet.
The drawing represents CircuitIR equations before Verilog-specific
temporary sharing or technology mapping.

## Exporting structural Verilog

The [half adder](LeanVHDLTest/Examples/LeanFiles/HalfAdder.lean) uses
`#synth_vhdl source` to show the gates in Infoview. The corresponding
command for a file writes the same module to standard output. Use `-o`
or `--output` to create a new file.

```sh
lake exe leanvhdl synth half_adder LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl -o half_adder.v
```

In Lean, `LeanVHDL.synthesize source` returns `Except String String`.
The command accepts `(top := "name")` for multiple entities,
`(imports := [cells])` for dependencies, and `(genericMap := "n => 2")`
for specialization. On the CLI, supply the top first, list files in
analysis order and use `--generic-map "n => 2"` for the same associations.

The CLI returns 2 for usage errors, 3 for input or synthesis errors and 4
for output errors. It refuses to overwrite a file. The Lean command also
preserves existing files and accepts an identical result when the editor
rechecks `(output := "half_adder.v")`. Relative destinations use the
working directory of the Lean process.

The [exporter](LeanVHDL/CircuitIR/Netlist/Verilog.lean) flattens unprotected
instances by default. Use `(hierarchical := true)` to retain each elaborated entity
and `(optimize := true)` to simplify equations. Both options work independently.
The CLI accepts `--hierarchical` and `--optimize`. To inspect a three-level
example with two different generic specializations, open a Lean file in this
checkout and run

```lean
import LeanVHDLTest.CircuitIR.Synthesis

open LeanVHDLTest.Synthesis

#synth_vhdl nested.source (top := "nested") (hierarchical := true) (optimize := true)

#synth_vhdl nested.source (top := "nested") (flatten := ["first", "second.u"])
```

The second command moves the first lane's register into `nested` and
keeps its child `u` as an instance. The other lane stays separate with its
own `u` inlined. The same selection works from the CLI with
`--flatten first --flatten second.u`. A nonempty selection enables
hierarchical export. Use full or top-relative instance paths, including
generate indices such as `lanes(1).u`. Quote parentheses in the shell.
Paths refer to the original design, so the order of selections has no effect.
A missing, ambiguous, repeated or top-level selection is an error.

Hierarchical output uses named ports and packed vectors on **all** modules,
including the top. Record fields become named ports such as `payload__data`.
The default flat output keeps the scalar interface. The
[register pair and generated tiles](LeanVHDLTest/CircuitIR/Synthesis/Hierarchy.lean)
show how repeated instances share definitions and retain separate state.

### Preserving a whole module or a delay line

Open [DelayLine.lean](LeanVHDLTest/Examples/LeanFiles/DelayLine.lean).
The first command shows two instances of the same inverter pair. One
retains its two stages and the other simplifies to a wire. The second
command protects the entire design.

To protect every instance of a VHDL entity, put the declaration and
specification **inside the entity**, after its ports.

```vhdl
entity delay_line is
  port (d : in bit; q : out bit);
  attribute dont_touch : string;
  attribute dont_touch of delay_line : entity is "true";
end entity;

architecture rtl of delay_line is
  signal tap : bit;
begin
  tap <= not d;
  q <= not tap;
end architecture;
```

Choose the smallest scope that covers the structure you need. Each row
assumes `attribute dont_touch : boolean;` is visible in that scope.

| Protect | Where to put the specification | VHDL |
| --- | --- | --- |
| Every implementation of an entity | Inside the entity | `attribute dont_touch of delay_line : entity is true;` |
| One architecture | After `architecture rtl of delay_line is`, before `begin` | `attribute dont_touch of rtl : architecture is true;` |
| One instance | In its parent's declarations, before `begin` | `attribute dont_touch of u_delay : label is true;` |
| One concurrent assignment | In the enclosing declarations, before `begin` | `attribute dont_touch of spare : label is true;` for `spare : probe <= a and b;` |
| Individual taps | After declaring the signals, before `begin` | `attribute dont_touch of tap1, tap2 : signal is true;` |

For a signal you can also declare `attribute keep : boolean;` and write
`attribute keep of tap : signal is true;`. LeanVHDL accepts Boolean values
and case-insensitive strings `true/false`, `yes/no`, `on/off` and `1/0`.
Use static values. A false specification adds no protection of its own.

To leave the VHDL unchanged, pass `(dontTouch := ["u_delay"])` to
`#synth_vhdl` or `--dont-touch u_delay` to the CLI. Protect all modules
with `(dontTouch := ["*"])` or `--dont-touch '*'`. The quotes prevent
shell expansion. Repeat the CLI option for more instances. A protected
child keeps its module even in flat mode, with the original scalar top
interface. A conflicting `--flatten` selection fails before writing a file.

[IEEE 1076-2008 clause 7.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=109)
defines the attribute mechanism. Synthesis tools interpret the directives.
LeanVHDL protects the extracted structure and emits preservation attributes
in Verilog. Check the mapped netlist for the intended stages and use
post-route timing analysis to measure the delay. A VHDL `after` clause
belongs to timed simulation and still causes a synthesis error.

### Inspecting optimizations

Call `machine.optimizationStats` on an extracted `Machine` to inspect the
equation counts, protection and storage bits. Use the same `hierarchical`,
`flatten` and `dontTouch` options as for `machine.toVerilog`. The counts
precede Verilog expression sharing and technology mapping. The `shared`
field counts duplicate combinational gates replaced with reads before
pruning. A replacement can still drive an observable output, so this
count can differ from `original - retained`.

Open [Synthesis.lean](LeanVHDLTest/Examples/LeanFiles/Synthesis.lean) and
compare the two `sharing_demo` commands. With optimization, both arms of
the mux read the same AND result. The mux and redundant wires disappear.
The marked signal and the unused labeled assignment each retain a separate
AND gate. See the [GHDL analysis limitation](VHDL2008StandardVsGHDL.md#attribute-on-a-concurrent-assignment-label)
when comparing the latter form.

Compare binary and one-hot encoding in the
[controller example](LeanVHDLTest/Examples/LeanFiles/Controller.lean).
`#synth_vhdl controller.source (encoding := .oneHot)` uses one bit per
enumeration literal. The CLI equivalent is `--one-hot`. A three-state
controller needs two bits with the default binary encoding. The
[sequencer](LeanVHDLTest/CircuitIR/Synthesis/Memory.lean) also shows
a registered address and a write followed by a read on the next edge.

Lake builds LeanVHDL as a shared library for importing modules. This
lets the editor execute the VHDL analyzer and synthesizer natively.
The first build includes native compilation and linking. To time a
particular example through the same Lake configuration, run
`lake build LeanVHDLTest.Examples.LeanFiles.Synthesis` after changing
the example and inspect the module's build time. An unchanged build
replays cached messages. Invoking `lean` directly without the shared
library uses the interpreter.

The [example circuits](LeanVHDLTest/CircuitIR/Synthesis.lean) also include
the `bank` memory and `wide` arithmetic tests. The
[synthesis contract](LeanVHDL/CircuitIR/Netlist/README.md) describes the
address restrictions, read-during-write behavior and division by zero.
Open [the Infoview examples](LeanVHDLTest/Examples/LeanFiles/Synthesis.lean)
to inspect a barrel shifter and nested arithmetic, a signed quantizer,
and a process using a function and an INOUT procedure. Select the command
line to display the generated module. Follow the definition of the fixture
to see its VHDL and the input vectors used by the comparison runner.
No external synthesizer or cell library is required. The
[D latch example](LeanVHDLTest/Examples/LeanFiles/Latch.lean) places the
module and a timed testbench in the same file. See the
[mapping and restrictions](LeanVHDL/CircuitIR/Netlist/README.md#structural-verilog)
for port names, unsupported timing and initialization.

For a sequence of stable binary vectors, use
`LeanVHDL.CircuitIR.Netlist.Machine.compile files top`, followed by
`machine.runBits vectors`. Supply a separate sample to establish the
initial clock level. To compare the exact same extracted circuit with
an external simulator, export it with `machine.toVerilog`. The
[sample order](LeanVHDL/CircuitIR/Netlist/README.md#state-and-sample-order)
specifies how latch updates, resets and clock edges interact.

## Logical libraries on the command line

The `eval`, `simulate` and `synth` commands initially place files in `work`.
Use `--work NAME` or `--work=NAME` before a group of files to select a
different library. Each group keeps its own meaning of `work` in the
VHDL source. A reference to another library needs a VHDL `library` clause.
Files stay in command-line order. Each invocation analyzes its sources
in memory, so supply the dependencies again on the next invocation.

The [half adder testbench](LeanVHDLTest/Examples/VHDLfiles/half_adder_bench.vhdl)
instantiates `cells.half_adder`. Its inputs cycle through all four pairs
every 20 ns. It checks the sum and carry 1 ns after each change.

```sh
examples=LeanVHDLTest/Examples/VHDLfiles
lake exe leanvhdl simulate work.half_adder_bench \
  --work=cells "$examples/half_adder.vhdl" \
  --work=work "$examples/half_adder_bench.vhdl" \
  --until 1ms --max-steps 1000000
```

An unqualified top belongs to the last file's library. A qualified name
such as `cells.half_adder` selects that library explicitly, including
when binding top-level generics. Basic names ignore case. Extended names
retain case and delimiters.

```sh
lake exe leanvhdl eval cells.half_adder 11 --work cells "$examples/half_adder.vhdl"
lake exe leanvhdl synth half_adder --work cells "$examples/half_adder.vhdl"
```

## Timed simulation from the terminal

Run the [three-edge counter](LeanVHDLTest/Examples/VHDLfiles/finish.vhdl)
from the repository root. The first run finishes at 25 ns Δ1 with a count
of three. The second stops at 12.5 ns with a count of one.

```sh
bench=LeanVHDLTest/Examples/VHDLfiles/finish.vhdl
lake exe leanvhdl simulate bench "$bench"
lake exe leanvhdl simulate bench "$bench" --until 12.5ns
```

After `lake build`, scripts can use `.lake/build/bin/leanvhdl` directly.
Pass the top entity first, then one or more files in analysis order.
Options can appear among the filenames. Use `--` before filenames that
begin with a dash. Use [`--work`](#logical-libraries-on-the-command-line) to group files by library.

```sh
.lake/build/bin/leanvhdl simulate bench "$bench" --json counter.json --vcd counter.vcd
.lake/build/bin/leanvhdl simulate bench "$bench" --stop-severity error --json -
```

| Option | Effect |
| --- | --- |
| `--input PATH` | Supply records for [STD.TEXTIO.INPUT](#textio-streams). |
| `--read-file NAME=PATH` | Load a host TEXT file into the named simulation file. Repeat for additional names. |
| `--write-file NAME=PATH` | Export a named TEXT file to a new host file. Existing paths are preserved. |
| `--until TIME` | Include every delta through this physical time unless the simulation terminates earlier. |
| `--max-steps N` | Allow up to N scheduler updates across the run. The default is 10,000. |
| `--max-deltas N` | Allow up to N delta cycles at one physical time. The default is 1,000. |
| `--strict-bounds` | Reject provable index, slice bound, array length and integer exponent failures during analysis, including in unreachable statements. Off by default. |
| `--max-statements N` | Limit the instructions executed per process activation. The default is 10,000. Large self-checking loops may need more. |
| `--stop-severity LEVEL` | Stop at or above `note`, `warning`, `error` or `failure`. The default is `failure`. Use `none` to record all messages and continue. |
| `--json PATH` | Save the [full trace](#full-json-result) with messages, status and source spans. |
| `--vcd PATH` | Save [settled signal values](#settled-vcd) for an external waveform viewer. |

Times require an explicit VHDL unit. Both `12.5ns` and `"12.5 ns"` are
valid. The decimal value must represent a whole number of femtoseconds.
The three budgets take positive integers. Setting `--until` leaves them in
place. One scheduler step processes a batch of updates at the next time or
delta. Initialization is free. For example, a 10 ns clock with an output
that toggles one delta after each rising edge takes three steps per period.
For 1 ms that circuit needs 300,000 steps. A larger circuit may need more
deltas between clock edges. Exceeding a budget produces a diagnostic and
exit status 3.

By default, the command prints a waveform table, messages and the reason
the run ended. Set one output path to `-` to send only that format to
standard output. Diagnostics go to standard error. The CLI creates new
files and refuses to overwrite an existing path. When both exports are
requested, JSON is written first and remains available if VCD export fails.

### Simulation exit codes

| Status | Meaning |
| --- | --- |
| `0` | Quiescence, requested time limit or explicit termination with omitted or zero status, with no error or failure messages |
| `1` | A severity threshold stopped the run, an error or failure was recorded, or the requested nonzero status is outside 1–255 |
| `2` | Invalid command arguments |
| `3` | Input, parsing, analysis, elaboration or simulation failed before producing a trace |
| `4` | An output could not be rendered or written |
| `1` through `255` from STD.ENV | An explicit nonzero status in this range passes through unchanged after successful output |

The explicit nonzero code takes precedence over recorded assertion errors.
`finish(0)` cannot erase an earlier failure. Even with `--stop-severity none`,
such a run returns `1`. The full signed argument remains in JSON. Application
codes can coincide with CLI error codes, so inspect `completion.request` for
the testbench's decision. A failure reported by the testbench still produces
a trace. A rejected design produces a diagnostic without opening export files.

## Timed simulation

[`LeanVHDL.trace`](LeanVHDL/Evaluate.lean) passes the design to
[`Simulation.runFiles`](LeanVHDL/Simulation.lean). The simulator initializes
the elaborated hierarchy and steps until the design settles, STD.ENV
ends the run, a message reaches the configured severity or the requested
time window ends.
The Infoview and headless tests consume the same trace.

To use a device defined in another Lean module, import that module and pass
its VHDL quotation in `imports`. Dependencies are analyzed in list order in
the VHDL library `work`. Top inference considers the final quotation only.
In the [shared bus example](LeanVHDLTest/Examples/LeanFiles/SharedBus/Bench.lean),
the interactive command and the headless call use the same designs.

```lean
import LeanVHDLTest.Examples.LeanFiles.SharedBus.Bench

open LeanVHDLTest.Examples.SharedBus

#trace_vhdl bench (imports := [transceiver]) (until := 40 ns)

def busTrace := LeanVHDL.trace bench (imports := [transceiver])
  (limits := .untilTime (.of 40 .ns))
```

The simulator supports scalar, array and record signals, dynamic indices
and slices, direct ports including `inout`, delayed
assignments, loops and procedures that can suspend. IEEE `std_logic` and
`std_logic_vector` resolve competing drivers per element. A driver can put
`Z` on a line to release it. Unresolved signals reject multiple sources.

Use `rising_edge` and `falling_edge` with bit, boolean or IEEE logic clocks.
A conditional wait listens to the signals in its condition unless it has an
explicit `on` list. A failed condition leaves the original timeout in place.
Signal history includes `'event`, `'active`, `'last_value`, `'last_event`,
`'last_active` and the current process's `'driving_value`.

### Arrays, records and subprogram arguments

The [composite bounds tests](LeanVHDLTest/Simulation/CompositeBounds.lean)
show how to return a record with an unconstrained field, index a word in
a ROM and write an array through a procedure that waits. To compare the
array, record, aggregate and subprogram suites with GHDL, run

```sh
LEAN_NUM_THREADS=2 lake --wfail exe ghdl_tests composites
```

The driver saves the checked outcomes in `.lake/test-results/composites.json`.
The same fixtures run in `lake test` without GHDL. See the
[compilation pipeline](CompilationPipeline.md#carry-bounds-through-composite-values)
for the rules on index ranges and copy-back.

### Generics and subprograms

Open the [generic operator bench](LeanVHDLTest/Examples/LeanFiles/GenericOperator/Bench.lean)
to inspect two instances of one package. The count changes at 5 and 15 ns.
The bit changes at 10 and 20 ns. Each instance selects a different operator
from its own argument types. The [pipeline](CompilationPipeline.md#specialize-a-generic-declaration)
explains where the compiler resolves the names.

The [native and comparison fixtures](LeanVHDLTest/Simulation/Generics.lean)
cover generic packages and subprograms, direct entity specialization,
deferred constants, indexed function results, individual associations,
converted ports and recursive calls. Run `lake test` for the native suite
and `lake exe ghdl_tests` for the optional comparison. The
[decision table](VHDL2008StandardVsGHDL.md#generic-instances-and-package-bodies)
lists cases for which GHDL cannot supply a simulation result.

The [transition example](LeanVHDLTest/Examples/LeanFiles/GenericOperator/Transition.lean)
runs one entity with two sets of top-level generics. Use
`#trace_vhdl transition (genericMap := "integer, 3, 5")` in Lean or pass
`--generic-map "integer, 3, 5"` to `leanvhdl simulate transition` before
the VHDL file path. VHDL named associations work in both forms. The
corresponding programmatic argument is `genericMap := some "integer, 3, 5"`
on `LeanVHDL.trace` or `Simulation.runFiles`.

The [additional paired tests](LeanVHDLTest/Simulation/Subprograms.lean)
cover generic signatures, unused bodies, component and block binding,
package storage, individual parameter associations and output conversions.
They also cover signal writes inside process-local impure functions,
`process(all)`, recursion with different signal actuals, variable defaults
and overloaded enumeration literals in ranges.

`Simulation.Limits.maxFunctionDepth` defaults to 64 and
`Simulation.Limits.maxProcedureDepth` defaults to 256.
`Semantic.Concurrent.Limits.maxFunctionDepth` separately limits
elaboration to 64 function frames by default. A depth violation yields
a diagnostic. A procedure may suspend with its frames intact. A function
may never suspend. Signal parameters require static names.

The quoted catalog still retains unbound templates for inspection.
For a generic component, a separate configuration can select a different
entity for one instance. The [rebinding test](LeanVHDLTest/Simulation/Declarations.lean#L88)
checks that its sibling keeps the default binding.

In `invert(q) => bits(1)` the child drives one element of a parent signal.
In `high(q(0)) => a` the conversion reads one element of the child port.
The [port tests](LeanVHDLTest/Simulation/PortConversions.lean#L162) also
check field slices, descending vectors and conversions in both directions.
An impure conversion can update a protected object. The simulator calls
it once during initialization and again on each active update of its source,
including a transaction that stores the previous value.

The [bounds tests](LeanVHDLTest/Simulation/PortBounds.lean) check which
range a child sees when the conversion changes the width or direction.
A plain function conversion of an input signal takes effect in the same
delta. Explicit `inertial` introduces another delta. The
[compilation pipeline](CompilationPipeline.md) describes how the network
also preserves a child's identity across direct and converted fields.

The [nested package test](LeanVHDLTest/Simulation/Declarations.lean#L270)
creates two instances with different word widths. The inner package body
uses an earlier private constant from the enclosing body. A client sees
only the public declarations of that instance.
The [nested generic test](LeanVHDLTest/Simulation/Declarations.lean#L310)
also specializes the inner package, then checks the result from each body.

In synthesis, a [converted input](LeanVHDLTest/CircuitIR/Synthesis/Hierarchy.lean#L110)
and [converted outputs, buffers and internal bidirectional ports](LeanVHDLTest/CircuitIR/Synthesis/PortConversions.lean)
use gates in the parent. The converter must be a supported type conversion
or a synthesizable pure function. The binary netlist checks that
each wire has a single driver. The [resolved model](#resolved-circuits)
uses the same converter for supported bitwise operations and wiring on
shared buses. The [converted pad](LeanVHDLTest/CircuitIR/Resolved.lean)
reverses a four-bit word on the way out and reverses the resolved value
again on the way back in.

Run `lake exe netlist_tests` for the truth tables and rejection cases.
Run `lake exe ghdl_tests synthesis --filter mapped_` for the GHDL and
Verilator comparisons. The [run record](tests/runs/synthesis-ports.json)
lists the tested designs, sample counts and export modes.
The [one-sided variants](LeanVHDLTest/CircuitIR/Netlist.lean#L172)
run separately in the native suite. GHDL 6.0.0
[rejects those associations](VHDL2008StandardVsGHDL.md#port-bounds-and-nested-generic-packages).

### Force and release in simulation

The [temporary fault example](LeanVHDLTest/Examples/LeanFiles/Scheduling/ForcedSignal.lean)
holds a wire low while its input rises. Select `#trace_vhdl source` to see
the wire recover at 4 ns. The testbench checks the value both before and
after the delta that applies the release.

The [pipeline](CompilationPipeline.md#force-and-release) explains which
side of a port changes and when the change is visible. The
[comparison results](tests/GHDL/Force.md) cover the default modes,
explicit modes, conditional and selected forces, unconstrained formals
and independent release of subelements.

### Guarded signals in simulation

Open [GuardedBus.lean](LeanVHDLTest/Examples/LeanFiles/Scheduling/GuardedBus.lean)
and select `#trace_vhdl source`. When `enable` falls at 1 ns the block's
`GUARD` changes in that cycle. The register driver disconnects at 2 ns
without changing the stored value. The bus driver disconnects at 3 ns
and the IEEE resolver returns `'Z'`. At 5 ns both drivers reconnect on
the following delta. These rules apply to the simulator. The executable
netlist does not implement timed disconnection.

The [pipeline](CompilationPipeline.md#guarded-signals) describes the scope
rules and execution order. Lean clients inspecting transactions or the
driver arrays in `State` and `Snapshot` now receive `Option Value`.
`none` means disconnected. `some value` includes driven high impedance.

### IEEE logic and custom resolution

The [logic package](LeanVHDL/Standard/VHDL2008/IEEE/StdLogic1164.lean)
supplies the declarations and lookup tables. Its scalar and vector operations
include reductions, mixed scalar/vector operands, shifts, rotations and
strength conversions. See [the compilation pipeline](CompilationPipeline.md#bind-ieee-logic-to-the-quoted-package)
for how Lean executes the package.

Open [Resolution.lean](LeanVHDLTest/Examples/LeanFiles/SharedBus/Resolution.lean)
to compare IEEE resolution with a wired-OR function. Inspect the interval
from 2 ns to 4 ns. The drivers disagree, so `standard_wire` reads `X` and
`or_wire` reads `1`. A custom resolver must be a supported pure function
taking an unconstrained array of contributions. The return value must
fit the resolved subtype. A whole-array or record resolver gets one
complete value per source. For element-wise resolution each scalar
resolver receives only the contributions to its own position.

Default safety bounds are 1,000 deltas per physical time, 10,000 total updates
and 10,000 instructions per process activation. Exceeding a safety bound reports
an error. Configure them with `maxDeltas`, `maxSteps` and `maxStatements`.

### Signed and unsigned arithmetic

Use `library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;`
in a VHDL quotation or a source file. The
[multiply-accumulate example](LeanVHDLTest/Examples/LeanFiles/Arithmetic/MultiplyAccumulate.lean)
multiplies two signed four-bit operands, extends the eight-bit product
and adds it to a ten-bit accumulator. Inspect `total` at 5, 15 and 25 ns.
Its values are 18, −2 and −16.

The [bit accumulator](LeanVHDLTest/Examples/LeanFiles/Arithmetic/BitAccumulator.lean)
uses `library ieee; context ieee.ieee_bit_context;`. It adds 13, 5 and 3.
The four-bit total changes to 13, 2 and 5. The carry is high from 15 to
25 ns. The widget and VCD export preserve the range `3 downto 0`.

| Package | Operand types | Example use |
| --- | --- | --- |
| `NUMERIC_STD` | Logic-based `SIGNED` and `UNSIGNED` | Arithmetic with unknowns and resolved signals |
| `NUMERIC_BIT` | Two-valued `SIGNED` and `UNSIGNED` | Arithmetic on binary inputs |
| `NUMERIC_STD_UNSIGNED` | `STD_ULOGIC_VECTOR` and its resolved subtype | Treat a logic vector as unsigned |
| `NUMERIC_BIT_UNSIGNED` | `BIT_VECTOR` | Treat a bit vector as unsigned |

The wrapper packages overload comparisons too. For example, importing
`ieee.numeric_bit_unsigned.all` changes equality on `BIT_VECTOR` to
unsigned numeric equality, which allows leading zeros. The two base
packages declare different types. Qualify the names when using both
in one design.

The leftmost bit has the greatest weight. `signed(bits)` and `unsigned(bits)`
reinterpret the same logic array. Use an explicit cast when changing
interpretation. The result width comes from the operation before assignment.

| Operation | Width and interpretation |
| --- | --- |
| Vector `+`, `-`, `minimum`, `maximum` | Larger operand width. Extend operands first. To keep a carry, widen an operand before addition. |
| Vector `*` | Sum of operand widths. A scalar multiplier is first converted at the vector width. |
| Vector `/`, `rem`, `mod` | Quotient uses dividend width. Remainder and modulus use divisor width. `rem` follows the dividend sign and `mod` the divisor sign. |
| `resize` | The second argument specifies a width or supplies a vector of that length. Signed narrowing retains the original sign and the low bits. |
| `to_unsigned`, `to_signed` | Keep the requested low bits. A nonzero width that cannot represent the argument produces a truncation warning. |
| `to_integer` | Decode weak and strong binary levels. Return zero and warn for an empty vector or a metavalue. A result outside the embedded 32-bit INTEGER range is an error. |
| `shift_right` and `srl` | On a signed input the function fills with the sign bit and `srl` fills with zeros. Rotations wrap at the operand width. |

For example, `resize(to_signed(7, 4), 3)` returns `011`. Direct conversion
with `to_signed(7, 3)` returns `111` and warns. Arithmetic on an unknown
operand generally produces an all-X vector. `DIVMOD` reports severity
`error` for a zero divisor. The default simulation continues with X bits for
`NUMERIC_STD` and zeros for `NUMERIC_BIT`. Both set `hasErrors`.
Set `stopSeverity := some .error` to stop on that assertion.

Binary, octal and hexadecimal TEXTIO operations accept numeric vectors.
Signed output pads the first group with the sign bit. Signed input checks
that discarded padding agrees with the sign. Use `GOOD` to test a read.

[The package evaluator](LeanVHDL/Standard/NumericStd.lean) bounds explicit
integer size requests to 100,000 bits. Warnings are recorded during process
execution. Constant evaluation outside a running process has no trace to
receive warnings. See [the compilation pipeline](CompilationPipeline.md#bind-and-execute-numeric-operations)
for type identity, range inference and specialized execution.

### Fixed-point arithmetic

Open the [gain stage](LeanVHDLTest/Examples/LeanFiles/Arithmetic/FixedGain.lean)
and place the cursor on `#trace_vhdl source`. The input and outputs are
`sfixed(1 downto -2)`. Their four bits have weights −2, 1, ½ and ¼. The
first input, 1.5, multiplied by 1.25 gives exactly 1.875 in
`sfixed(3 downto -4)`. Rounding to the nearest quarter gives 2, outside
the four-bit range. The saturated output reads `0111` (1.75) and the
wrapped output reads `1000` (−2). The waveform and VCD retain the
original indices. Use `to_string` in a VHDL report to see the binary point.

`ieee.fixed_pkg` provides `sfixed` and `ufixed`. The default instance
rounds ties to even, saturates on overflow and uses three guard bits.
Import `ieee.fixed_float_types.all` for `fixed_wrap`, `fixed_saturate`,
`fixed_round` and `fixed_truncate`. You can override a policy on the
individual call or instantiate `ieee.fixed_generic_pkg`. Each instance
declares distinct types. The [package tests](LeanVHDLTest/Standard/Fixed.lean)
include a pair of instances with different defaults.

Addition keeps a carry bit and multiplication keeps the full product.
Use `resize` to change the binary point or drop high bits. A vector
assignment of equal length copies elements by position. It does not
rescale them. A raw logic vector passed to `to_sfixed` or `to_ufixed`
supplies the bits, while a numeric vector supplies an integer.

The [pipeline](CompilationPipeline.md#evaluate-fixed-point-expressions)
explains how conversion, division, rounding and diagnostics work. The
implementation limits widths, absolute indices and guard counts to
100,000. Conversion to `INTEGER` checks the simulator's 32-bit range.
The [math packages](#real-and-complex-numbers) are available in fixed-point designs.
See the [comparison results](VHDL2008StandardVsGHDL.md#fixed-point-package-decisions)
for external test coverage and the selected-name difference.

### Floating-point arithmetic

[The precision example](LeanVHDLTest/Examples/LeanFiles/Arithmetic/FloatingPrecision.lean)
adds 1, 2 and 3 to 16,777,216. At that magnitude consecutive `float32`
values are two apart. The first addition rounds back to 16,777,216.
The third rounds up to 16,777,220. The `float64` signal retains all
three increments. Place the cursor on `#trace_vhdl source` to inspect
the two packed words in Infoview.

Use `library ieee; use ieee.float_pkg.all;` for the default instance.
Its array subtype `float32` has range `8 downto -23`. The sign occupies
index 8, the exponent occupies 7 through 0, and the fraction occupies
−1 through −23. `to_string` separates those fields with colons.
`to_hstring` displays the packed bits. The two other standard subtypes
are `float64` and `float128`. A custom `float(e downto -f)` supports
3 through 17 exponent bits and 3 through 16,384 fraction bits.

`to_float(x, e, f)` interprets a logic vector as raw bits and a numeric
operand by value. For a quotient at binary128 precision, convert the
operands before division. `to_float(1.0 / 3.0, 15, 112)` receives a REAL
quotient with binary64 precision. The [native examples](LeanVHDLTest/Standard/Floating.lean)
compare the two encodings and also demonstrate custom package defaults,
`break_number`, `normalize`, conversions to fixed point and TEXTIO.

The [pipeline](CompilationPipeline.md#evaluate-floating-point-expressions)
explains range propagation, rounding, intermediate registers and special
values. See the [package decisions](VHDL2008StandardVsGHDL.md#floating-point-package-decisions)
for non-obvious results, including the behavior of `finite` and `copysign`.

### Real and complex numbers

[Quadrature](LeanVHDLTest/Examples/LeanFiles/Arithmetic/Quadrature.lean)
samples a rotating point every 5 ns. Open the example and select
`#trace_vhdl` to see the two coordinates a quarter period apart.
`MATH_REAL` supplies the angles and rounding. `MATH_COMPLEX` supplies
the rectangular and polar records, arithmetic and conversions.

Scalar REAL and user-defined floating-point types use [binary64](LeanVHDL/Standard/Binary64.lean).
Each typed expression rounds to nearest, with ties to even. This includes
intermediate results in constants and in processes. The evaluator preserves
subnormals down to 2⁻¹⁰⁷⁴ and diagnoses overflow. It represents both signs
of scalar zero as the same rational zero. IEEE FLOAT arrays preserve the
sign bit and their declared precision. Expressions that still have type
`universal_real` retain exact rational arithmetic until conversion.
Last-place differences in elementary functions can depend on the platform
math library.

Out-of-domain calls produce error assertions in a running process.
`exp` returns zero for inputs at or below `-log(real'high)` and
`real'high` after reporting an input above `log(real'high)`.
Other nonfinite host results stop evaluation with a range diagnostic.
The [pipeline](CompilationPipeline.md#evaluate-real-and-complex-math)
explains package identity, rounding and variable storage. The
[comparison ledger](VHDL2008StandardVsGHDL.md#math-package-decisions)
records the precision and severity choices.

### Assertions and reports

The [self-checking AND gate](LeanVHDLTest/Examples/LeanFiles/Verification/AndGate.lean)
reports progress and checks the output twice. To run it in another Lean
file and fail a headless check if the trace contains errors, use

```lean
import LeanVHDLTest.Examples.LeanFiles.Verification.AndGate

open LeanVHDLTest.Examples.Verification.AndGate

#trace_vhdl source (stopSeverity := some .error)

#eval show IO Unit from do
  let result ← IO.ofExcept (LeanVHDL.trace source (limits := {stopSeverity := some .error}))
  if result.hasErrors then
    throw (IO.userError s!"AND gate failed with {repr result.messages}")
```

| Statement | When a message is emitted | Default severity |
| --- | --- | --- |
| `report expression` | Whenever the statement executes | `note` |
| `assert condition report expression` | Only if the condition is false | `error` |
| `assert condition` | On failure, with text `Assertion violation` | `error` |

Both statements support an explicit `severity` expression. A successful
assertion skips the message and severity expressions. Supported message
expressions include string literals, concatenation and `'image` for integers,
enumerations, real values and time. Time images use the simulation resolution
of 1 fs. User-defined physical types use their primary unit. The
[scalar tests](LeanVHDLTest/Simulation/ScalarText.lean) check a distance
image in millimetres and convert it back with `'value`.

`Simulation.Limits.stopSeverity` sets the lowest severity that stops
execution. The order is `note`, `warning`, `error`, `failure`. LeanVHDL
defaults to `some .failure` so several errors can be inspected together.
Use `some .error` to stop on the first error or failure, or `none` to record
all messages and continue subject to the other limits.

- A severity stop returns a trace with `completion == .severityLimit`.
  The triggering message and signal changes already committed are available.
  Later statements and queued updates do not execute.
- `Trace.hasErrors` counts both reports and failed assertions at severity
  `error` or `failure`, independent of the cutoff. Check this flag explicitly
  when using a trace as a test result. `#trace_vhdl` displays the result
  without turning a VHDL message into a Lean elaboration failure.
- Each entry in `Trace.messages` records the instant, statement kind,
  severity, text, process ID, hierarchical path and statement origin.
  Source indices refer to the imported designs in order, then the main design.

Open [Sampling.lean](LeanVHDLTest/Examples/LeanFiles/Verification/Sampling.lean).
Click a message time to move cursor A to that delta. Click a source location
to reveal the statement. The warning at 2 ns Δ0 links to the package body.
The note at Δ1 links to the caller. The terminal table preserves both
messages even when the signal columns show only settled values.

### Explicit termination

Both `std.env.stop` and `std.env.finish` return the trace to the Lean
caller immediately. The optional argument is a signed VHDL `INTEGER`.
An omitted argument gives `none`. An explicit zero gives `some 0`.
The Infoview footer shows the selected procedure, status, time, delta
and process path. Click the source position to reveal the call.

```lean
import LeanVHDLTest.Examples.LeanFiles.Verification.Finish

open LeanVHDLTest.Examples.Verification.Finish

#eval show IO Unit from do
  let result ← IO.ofExcept (LeanVHDL.trace source)
  let .finished request := result.completion
    | throw (IO.userError s!"unexpected completion {repr result.completion}")
  unless request.status == some 0 && !result.hasErrors do
    throw (IO.userError "the clocked check failed")
  IO.println s!"{request.path} finished at {request.instant.time.format .ns}"
```

In [Finish.lean](LeanVHDLTest/Examples/LeanFiles/Verification/Finish.lean)
the checker waits a delta after each rising edge. At 25 ns Δ1 it sees the
updated count of three and calls `finish(status => 0)`. The 30 ns falling
edge remains unexecuted. In [Stop.lean](LeanVHDLTest/Examples/LeanFiles/Verification/Stop.lean)
a timeout returns `.stopped` with status 7 before the response arrives.

LeanVHDL treats both calls as terminal for the current run. It provides
no interactive resume after STOP. A later `Simulation.step` returns the
same state. A fresh `LeanVHDL.trace` starts independently. The status
never becomes a host exit code inside the library. `Trace.hasErrors` still
reflects the severity of recorded messages, independent of the status.
Neither procedure depends on the severity cutoff. Setting
`stopSeverity := none` leaves explicit termination enabled.

### Sequential execution

The [controller](LeanVHDLTest/Examples/LeanFiles/Sequential/Controller.lean)
illustrates the distinction between a variable and a signal. At 25 ns,
`next_phase` returns `acknowledge`. The assignment `state := next_phase(...)`
changes the variable immediately, so the next two statements read the new
state. The assignments to `busy` and `ack` schedule their updates for Δ1.
The process keeps its state when it reaches the next wait.

[Bindings](LeanVHDL/Simulation/Bindings.lean) uses declaration identities
to distinguish objects with the same spelling. Each elaborated process starts
with its own initial variable values. The [interpreter](LeanVHDL/Simulation/Execute.lean)
keeps these bindings across suspensions and restarts. A loop or subprogram
adds its own bindings to the front of the list. Leaving that scope drops those
bindings while preserving changes to enclosing variables. Labelled `next`
and `exit` can unwind several nested loops.

The [statement compiler](LeanVHDL/Simulation/Process.lean) prepares static
`case` choices once. Each execution evaluates the selector once and tests
the alternatives in order. Discrete ranges use inclusive bounds in their
declared direction. The [behavior validator](LeanVHDL/ResolvedCore/Semantic/Behavior/Validate.lean)
checks choice overlap, coverage and the placement of `others`.

#### Subprogram calls

The [ALU bench](LeanVHDLTest/Examples/LeanFiles/Sequential/ALU/Bench.lean)
imports a [package](LeanVHDLTest/Examples/LeanFiles/Sequential/ALU/Operations.lean)
that declares `compute` and defines it in the package body. Analysis,
elaboration and simulation share [`Program.bodyFor?`](LeanVHDL/ResolvedCore/Semantic/Behavior/Model.lean).
The public declaration selects the body, whose formal parameters have their
own declaration IDs. Each call initializes its local constants and variables
in declaration order. The adder's carry therefore starts at zero on every call.

| Parameter | What the callee observes | What the caller observes |
| --- | --- | --- |
| Constant input | The value at entry | No change |
| Variable input | A local copy of the input | No change |
| Variable `inout` | A writable copy of the input | The final value on return |
| Variable `out` | A fresh value initialized from the formal subtype | The final value on return |
| Signal | The associated signal with its current history | Signal assignments take effect through the scheduler |

LeanVHDL uses copying for supported vector variable parameters, a choice
permitted by [VHDL-2008 §4.2.2.2](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf#page=35).
The caller's destination is selected at entry, even if an index changes
during a procedure wait. Copy-back checks the destination subtype.

### Local arrays

The [scratchpad](LeanVHDLTest/Examples/LeanFiles/Arrays/Scratchpad.lean)
stores four words in a process variable. The waveform shows the selected
address and input and output words. Writes on the first two rising edges
store `1010` and `0101`. The third edge reads `1010` from the first address.

The simulator supports indexed reads and writes on constrained local
arrays, including user-defined types, arrays of arrays and matrices.
Indices and local slice bounds can change during execution. Each
unconstrained value parameter carries the ranges of its actual argument.
Whole array assignments pair elements by position, so opposite directions
are allowed. A slice must follow its own prefix's direction. A selection
such as `word(other'range)` uses the bounds and direction of `other`.

A one-dimensional array alias may give the same object a different
range with the same length. Writing through the alias updates the
original variable or signal by position. The
[pipeline](CompilationPipeline.md#array-slices-and-alias-views)
describes the index mapping and overlap checks.

### Local records

The [packet buffer](LeanVHDLTest/Examples/LeanFiles/Records/PacketBuffer.lean)
stores a header and payload at each of two addresses. At 25 ns,
`slots(address).info.valid := '0'` clears one bit. The tag and payload
still read back as 2 and `1010`. At 35 ns the second slot still has a
valid entry.

Local records support whole-value assignment, equality, positional and
named aggregates, grouped choices, `others`, field reads and nested writes.
Functions can return records. Procedures can receive records or selected
fields. A write through an `out` parameter retains its original destination
across a wait. The [pipeline](CompilationPipeline.md#record-fields-and-mixed-selections)
explains how field identities and subtype checks survive these operations.

### Composite signals and ports

Open the [lane selector bench](LeanVHDLTest/Examples/LeanFiles/LaneSelector/Bench.lean).
Its [imported selector](LeanVHDLTest/Examples/LeanFiles/LaneSelector/Selector.lean)
takes two records and forwards one of them after 1 ns. Compare
`bench.inputs(2).data` with `bench.mux.inputs(1).data`. The labels differ
because the two declarations use opposite directions. At 6 ns the
output payload becomes `0101`. The valid bit rises separately at 9 ns.

Use `#trace_vhdl bench "result" (imports := [selector])` to display both
fields, or use `"bench.result.data"` for the bus alone. In Lean,
`trace.history "result"` returns whole packets. After applying
`trace.waveforms`, the projected trace accepts individual field names.
The [storage layout](CompilationPipeline.md#storage-layout) explains
how the simulator separates drivers and rebuilds each packet.

### Multidimensional aggregates and assignment targets

The [Gray code example](LeanVHDLTest/Examples/LeanFiles/Arrays/GrayCode.lean)
declares a four-by-two bit matrix and assigns its selected row to two
signals. Follow `address` from 0 to 3 and back to 0. Only one output bit
changes at each step. The [aggregate tests](LeanVHDLTest/Simulation/Aggregates.lean)
also exercise inferred dimensions, string rows, named choices, null rows,
array conversions, local slices, delayed assignments and overlapping
destinations. The [pipeline](CompilationPipeline.md#building-aggregates-and-distributing-assignments)
explains how the compiler orders choices and evaluates each source.

The runtime preserves the ranges of open array parameters and user
function results. A constrained matrix checks each dimension on
assignment. [Array-valued associations](LeanVHDLTest/Simulation/ArrayAssociations.lean)
can obtain their lengths at runtime. [Array aliases](LeanVHDLTest/Simulation/Arrays.lean)
can reverse direction or change the index labels while preserving the
positions in the original object. [Open elements and record fields](LeanVHDLTest/Simulation/CompositeBounds.lean)
can acquire bounds from their actual values. Individual cases still need
compatible shapes and bounds.

### Function execution

Functions run synchronously. A function and any calls it makes consume
the same instruction budget as the calling expression. A missing result
reports `missingReturn`. A nonterminating loop reports `executionLimit`.
The [sequential tests](LeanVHDLTest/Simulation/Sequential.lean) exercise
both failures, parameter passing across waits and exact output histories.

### Scheduling a simulation cycle

The [network](LeanVHDL/Simulation/Network.lean) maps scalar drivers to signal
leaves. The [process compiler](LeanVHDL/Simulation/Process.lean) prepares
signal reads, assignments and sensitivity lists for each instance. The
[interpreter](LeanVHDL/Simulation/Execute.lean) saves the continuation of a
process when it suspends.

After initialization the [scheduler](LeanVHDL/Simulation/Scheduler.lean)
repeats these steps.

1. Find the earliest pending driver transaction, attribute timer or process
   timeout. At the current physical time, advance the delta index. At a later
   physical time, reset the index to zero.
2. Commit all driver transactions due together. Propagate connected ports,
   resolve competing drivers and update signal histories. A write can create
   activity without changing the effective value.
3. Update [implicit signals](LeanVHDL/Simulation/Implicit.lean) in dependency
   order. Evaluate wait conditions against the resulting snapshot. Ordinary
   processes schedule new transactions while reading that same snapshot.
4. Remember each resumed postponed process until no ordinary updates remain
   at this physical time. Run it once against the settled snapshot. After
   initialization, a postponed process that creates an extra delta produces
   a `postponedDelta` diagnostic.

### Delays and signal activity

[Waveform projection](LeanVHDL/Simulation/Projection.lean) operates on one
scalar driver at a time. An assignment replaces pending transactions at or
after its first new transaction. Transport keeps all earlier transactions.
Inertial delay keeps those strictly before the rejection cutoff and the
uninterrupted suffix with the same value as the first new transaction.
Every element of the newly assigned waveform survives this operation.

Open [Inertial](LeanVHDLTest/Examples/LeanFiles/Delay/Inertial.lean) at
`#trace_vhdl source`. Two assignments read the same input, `pulse`.
The names `shifted` and `filtered` identify the two outputs in this example.

```vhdl
shifted <= transport pulse after 5 ns;
filtered <= pulse after 5 ns;
```

The transport assignment copies each input edge 5 ns later. VHDL uses
inertial delay by default. When the input falls at 5 ns, the pending rise
on `filtered` at 6 ns is cancelled. Both outputs carry the wider pulses.

| Input high | `shifted` high | `filtered` high |
| --- | --- | --- |
| 1–5 ns | 6–10 ns | Never |
| 11–16 ns | 16–21 ns | 16–21 ns |
| 22–28 ns | 27–33 ns | 27–33 ns |

[Transport](LeanVHDLTest/Examples/LeanFiles/Delay/Transport.lean) isolates
the first assignment. [Rejection](LeanVHDLTest/Examples/LeanFiles/Delay/Rejection.lean)
uses `reject 5 ns inertial pulse after 10 ns`. The longer delay leaves the
5 ns pulse's leading edge pending at the cutoff, so only the 6 ns pulse passes.
[Cancellation](LeanVHDLTest/Examples/LeanFiles/Delay/Cancellation.lean) shows
how a later assignment replaces pending transactions on the same driver.

In [Attributes](LeanVHDLTest/Examples/LeanFiles/Scheduling/Attributes.lean),
the line changes at 2 ns and receives the same value again at 4 ns.
`line'stable(3 ns)` becomes true at 5 ns because it tracks changes.
`line'quiet(3 ns)` waits until 7 ns because it tracks activity.
`line'transaction` toggles once per active cycle and `line'delayed(2 ns)`
copies each change two nanoseconds later.

Expand 2 ns in [Postponed](LeanVHDLTest/Examples/LeanFiles/Scheduling/Postponed.lean).
The ordinary observer samples the old output on the clock edge. The postponed
observer samples after both zero-delay assignments settle. Both observers
publish their samples at 3 ns.

### Trace data and time units

`LeanVHDL.trace source` returns an `Except String LeanVHDL.Simulation.Trace`.
Use `result.history "clk"` for initial values and changes with exact times and
delta indices. The convenience method `result.samples "c"` applies only to
zero-time traces. For an elaborated design, `Simulation.start` and
`Simulation.step` expose each update individually.

[TimeUnit and Duration](LeanVHDL/Time.lean) are available through `import LeanVHDL`.
The eight standard units are `fs`, `ps`, `ns`, `us`, `ms`, `sec`, `min` and `hr`.
Conversions use exact rational numbers. Simulation durations are nonnegative
whole femtoseconds. This example uses the [clock testbench](LeanVHDLTest/Examples/LeanFiles/Clock.lean).

```lean
import LeanVHDLTest.Examples.LeanFiles.Clock

open LeanVHDL LeanVHDLTest.Examples.Clock

#eval TimeUnit.convert 1 .ns .ps             -- 1000

#eval (Duration.of 5 .ns).format .us         -- "0.005 us"

#eval Duration.ofRat? (1 / 10) .fs           -- none

def clockTrace := LeanVHDL.trace source (limits := .untilTime (.of 100 .ns))
```

Use `result.elapsed.inUnit .ns` for the trace duration and
`event.time.inUnit .ps` for an event timestamp. The trace's `completion`
distinguishes quiescence from reaching the inclusive time limit.

## Waveforms in the Infoview

[Waveform](LeanVHDL/Widgets/Waveform.lean) stores a shared timeline and
sparse changes per signal. [Viewer](LeanVHDL/Widgets/Viewer.lean) retains
all delta indices when it collapses a physical time to its settled sample.
Zoom, pan, cursor placement and signal selection reuse that data.
[Navigation](LeanVHDL/Widgets/Navigation.lean) connects a displayed signal
to its source declaration when location information is available.

Place the cursor on either command to inspect a 10 ns clock and its zero-delay copy.

```lean
import LeanVHDLTest.Examples.LeanFiles.Clock

open LeanVHDLTest.Examples.Clock

#trace_vhdl source (until := 1 us)

#trace_vhdl source (until := 5 ns) (deltas := true) (unit := ps)
```

The first command records 1 µs and opens a window on the first few clock
periods. The second shows individual updates at the first edge. At 5 ns the
clock rises in Δ0 and its copy follows in Δ1. The time bound includes every
update at that instant.

| To inspect | Use |
| --- | --- |
| Clock period | Drag across the signal or ruler from 5 ns to 15 ns. The shaded interval shows **Δt 10 ns**. Clear it with **×**. |
| One update | Select A or B and use the single arrows to step. The value column follows both cursors. |
| Propagation at one time | Select the 5 ns cursor and choose **Expand Δ**. Step from Δ0 to Δ1 to see the copy change. |
| Longer runs | Use **+**, **−** and **Fit** to zoom. Pan with the slider or double arrows. |
| Instances | Open **Signals** to filter by path and toggle individual signals or a whole instance. Use **Arrange** to move or hide rows. |
| Vector bits | Use the triangle beside a vector. Hover over the name for its declared range. Each bit follows the same cursors as its parent. |
| Saving results | In the third toolbar row, enter a name without an extension and choose **Save VCD** or **Save JSON**. |
| Declarations | Click a linked signal name to reveal the original identifier in Lean or an included VHDL file. |

Both cursors snap to the nearest simulated instant. To place them separately,
click the start, then Shift-click the end. You can also choose **Set B** before
clicking the end. Select **A** or **B** to reposition that cursor. When both
points are at the same physical time, the readout also shows the number of
delta cycles between them.

The **Physical time** view spaces transitions by elapsed time. Expanding
deltas switches the axis to **Update order**, with equal spacing between
successive observations. The cursor interval always measures physical time.
Use **All Δ** to expand or collapse the entire trace.

Try [Hierarchy.lean](LeanVHDLTest/Examples/LeanFiles/Hierarchy.lean) to compare
two instances of the same entity. Source links are available for named
`vhdl … where` blocks, `#include_vhdl` and direct quotations. A computed tree
without a known source location still displays its signals.

The **Time unit** menu changes the entire axis without rerunning the simulation.
Auto selects the largest unit that gives every timestamp an integer label,
including zero. For the clock the labels begin at `0 ns`, `5 ns`, `10 ns`.
Use `(unit := ps)` to set the initial display and the terminal table to
picoseconds. The stop time can use a different unit. Fractional stop times
such as `(until := 12.5 ns)` must represent whole femtoseconds.

For a design that settles without advancing physical time, LeanVHDL displays
delta cycles by default. Open [DeltaChain.lean](LeanVHDLTest/Examples/LeanFiles/DeltaChain.lean) and
place the cursor on `#trace_vhdl source`. The three signals start low. Select
Δ1, Δ2 and Δ3 to watch the change propagate from `a` to `b` to `c`. Each
delta is a separate update cycle at the same physical time. In a terminal,
Lean prints the corresponding table.

```text
0 fs     Δ0  Δ1  Δ2  Δ3
bench.a   0   1   1   1
bench.b   0   0   1   1
bench.c   0   0   0   1
```

Use `#trace_vhdl source "c"` to show one signal, or supply a full path such
as `"bench.c"`. Both commands accept `(top := "bench")` after their arguments
when the source contains multiple entities.

## Exporting a run

Open [SharedBus/Export.lean](LeanVHDLTest/Examples/LeanFiles/SharedBus/Export.lean)
and place the cursor on `#trace_vhdl`. Expand `bench.lines` and step to 15 ns.
The vector reads `1XX0`. Indices 2 and 1 have conflicting drivers. In the
third row, replace `waveform` with `bus` and select **Save VCD** and **Save JSON**.
Look for `bus.vcd` and `bus.json` beside `Export.lean`. Each contains the entire
run, including signals outside the current selection and zoom window.

The [save handler](LeanVHDL/Widgets/Export.lean) accepts a base name made
of letters, digits, hyphens and underscores. The Lean server takes the
directory from the document containing the command, even when the circuit
comes from an imported module or an included VHDL file. It creates a new
file only on request. The row shows the path or an error. If a file already
exists, choose a different name. Changing the code, moving the cursor and
building the project never trigger a save.

### Settled VCD

[`Trace.toVcd`](LeanVHDL/Simulation/Vcd.lean) returns `Except String String`.
It writes a sample at zero after all initialization deltas, emits subsequent
changes at integer femtosecond timestamps and includes the final observation
even when the last statement changed no signal. It uses the last available
delta if a run was interrupted. Each scope corresponds to an instance.
Names that need escaping use `_v_` followed by decimal Unicode code points
separated by underscores. JSON retains the original names.

| Signal | VCD representation |
| --- | --- |
| Bit, boolean | One bit, with false encoded as zero |
| IEEE logic | `0` and `L` become `0`, `1` and `H` become `1`, `Z` stays `Z`, and `U`, `W`, `-` and `X` become `X` |
| Bit, logic, numeric, fixed-point and floating-point vectors | One word in declaration order with the original `[left:right]` bounds |
| Records and unpacked arrays | Separate channels for scalar fields and buses, labelled with declared indices |
| Other enumerations | Unsigned position in declaration order, using enough bits for all literals |
| Standard integer and time | Signed two's complement, 32 bits for integers and 64 bits for femtoseconds |

VCD export reports an error for an empty signal set, null vectors, unsupported
numeric types such as real, and values outside the selected width. JSON remains
available in these cases. A pulse entirely inside one physical time can vanish
from VCD. See the [17 fs example](LeanVHDLTest/Examples/LeanFiles/Scheduling/Glitch.lean).

### Full JSON result

[`Trace.toJson`](LeanVHDL/Simulation/Json.lean) and `Lean.toJson` produce the
same version 1 document. Object identifiers belong to one run. Match each
event's `object` to the corresponding signal, even if its array position differs.

| Field | Contents |
| --- | --- |
| `signals` | Object ID, local and hierarchical names, original scope segments, declaration origin, type ID and owner, literal table, vector range and initial value |
| `instants` | Every observed `timeFs` and `delta`, including silent wake-ups and the final bound |
| `events` | Effective changes in simulation order with object, instant and value |
| `outputLines` | Ordered STD.TEXTIO.OUTPUT records, without line endings |
| `files` | External names mapped to ordered arrays of VHDL values. TEXT records use CHARACTER positions. |
| `messages` | Report or assertion, severity, text, instant, caller ID and path, source origin |
| `completion` | `kind` and an optional `request` with STD.ENV call site, caller, instant and status. An omitted status is `null`, distinct from `0`. |
| `hasErrors` | Whether any message reached error or failure, independent of the stop policy |

Times use decimal strings. Exact numeric signal values use strings, including
fractions. Enumeration values use zero-based positions in `literals`. A vector
is an array of positions in declaration order. Start at `vectorRange.left` and
increment if `ascending` is true or decrement otherwise. Origins contain a
zero-based input index and an optional half-open UTF-8 byte span.

An unpacked composite has an additional `parts` array. Each part gives
its display suffix, type, literals, optional bus range and the zero-based
positions to follow in a value. A record stores its children in `fields`.
A matrix stores one element per index tuple with the last index varying
fastest. A nested array stores an array at each outer position.

For headless Lean programs, `trace.writeVcd path` and `trace.writeJson path`
write to the caller's chosen paths. These IO functions replace existing files.
The widget uses exclusive creation. Both interfaces render the same bytes
and validate VCD before opening a file.

## Publishing a source release

Set the same version in `lakefile.toml`, `CITATION.cff` and the README
BibTeX entry. Update the release date and citation month and year.
For 0.1.0, the citation uses 21 December 2026, the day of the first push
to `origin/main` (commit `206ba90`). GitHub records the publication time
of the tagged release separately.

Commit the changes and push them to `main`. Write the release notes in
Markdown and use them as the message of an annotated tag on that commit.
For example, to publish version 0.1.0 from a reviewed checkout of `main`,
run these commands once.

```sh
git tag -a v0.1.0 --cleanup=verbatim -F notes/release/v0.1.0.md
git push origin refs/tags/v0.1.0
```

Pushing the tag starts [native CI](.github/workflows/ci.yml). It checks
that the tag matches both version fields and runs the same build, tests
and browser checks as a branch push. Only the release job has permission
to publish. It verifies the tag still points to the tested commit and
uses the annotation as the release notes. GitHub provides ZIP and tar.gz
source archives. A branch push alone never publishes a release.

## Building and testing

Run the commands below from the repository root. Start with the same two
commands as [native CI](.github/workflows/ci.yml).

```sh
lake build
lake test
```

`lake build` builds the library and the `leanvhdl` CLI. `lake test` builds the
[test driver](TestDrivers/All.lean) and executes [`LeanVHDLTest.run`](LeanVHDLTest/Suites/Native.lean),
including on cached builds. Both commands work without GHDL. CI runs them on
pushes and pull requests using the pinned [Lean toolchain](lean-toolchain)
and [dependency manifest](lake-manifest.json).

The native suite covers parsing through elaboration, netlist evaluation,
timed simulation, waveform data, embedded designs and file inclusion.
The test executable depends on the CLI so `lake test` also exercises the
compiled command on a fresh checkout. The [command-line suite](LeanVHDLTest/Simulation/CommandLine.lean)
compares the quoted, included and external counter runs. Native CI also
runs the checked-in VHDL file through Lake and checks both export files. A
successful run exits with status zero and ends with checks for all 29
bundled STD and IEEE sources. For a local review that treats warnings as
errors, run both commands with `--wfail`.

```sh
lake --wfail build
lake --wfail test
```

### Test reports

The [test index](tests/README.md) links to the tables and their
[JSON snapshots](tests/data). To run a set and update its snapshot and
tables, use Python 3.9 or later from the repository root. The generator
uses only the Python standard library.

| Command | What it runs |
| --- | --- |
| `python3 tools/test_reports.py native` | `lake test` with one result per suite |
| `python3 tools/test_reports.py language` | Run just the language comparisons and write a separate table to `.lake/test-results/language.md`. Append `--reuse` to render the latest focused JSON without running either simulator. |
| `lake exe ghdl_tests language` | Run self-checking language designs and write the observed outcomes to `.lake/test-results/language.json`. The combined comparison snapshot stays intact. |
| `python3 tools/test_reports.py nvc` | [Three-way comparisons](tests/NVC/README.md) on shared local fixtures. Requires GHDL and NVC. |
| `python3 tools/test_reports.py local` | The combined local GHDL comparison driver |
| `python3 tools/test_reports.py scheduling` | [Simultaneous updates and delays](tests/GHDL/Scheduling.md), [independent clocks](tests/GHDL/ClockDomains.md), [exponent types](tests/GHDL/Powers.md), [shared memory](tests/GHDL/SharedMemory.md), [processor hazards](tests/GHDL/Pipeline.md), [chained FIFOs](tests/GHDL/FIFOChain.md) and [UART](tests/GHDL/UART.md) |
| `python3 tools/test_reports.py rtl` | [Generic type constraints](tests/GHDL/GenericTypes.md) and [upstream RTL simulations](tests/GHDL/RTL.md) |
| `python3 tools/test_reports.py ghdl` | The RTL group, syntax checks across the GHDL testsuite and the enabled Billowitch VESTs |
| `python3 tools/test_reports.py ieee` | IEEE package file listing, numeric configurations, separate length probes and adapted worker tests |
| `python3 tools/test_reports.py all` | Native, local, scheduling, GHDL and IEEE comparisons |
| `python3 tools/test_reports.py all --verify` | Run all five sets and compare them with the checkout without updating tracked files |
| `python3 tools/test_reports.py inputs` | Check the pinned upstream file names and contents without invoking either simulator |
| `python3 tools/test_reports.py stats` | Calculate [the counts](tests/Statistics.md) from the JSON snapshots offline |
| `python3 tools/test_reports.py render` | Rebuild Markdown from the stored snapshots and annotations offline |
| `python3 tools/test_reports.py check` | Verify that Markdown agrees with the snapshots without writing files |

For changes to signal histories or the scheduler, run the focused
comparison with GHDL 6.0.0 on the path. It uses embedded VHDL sources
and requires no checkout of the upstream suites.

```sh
LEAN_NUM_THREADS=2 python3 tools/test_reports.py scheduling --verify
```

The [bus test](LeanVHDLTest/Simulation/Collisions.lean) computes the
expected value from each pair of inputs independently of the IEEE
resolver. The two instance orders each cover 256 transitions. The
assertions check individual deltas, including activity that a waveform
sampled once per physical time could miss. The
[delayed signal tests](LeanVHDLTest/Simulation/Delayed.lean) compare
selected elements with explicit transport assignments. Each tool must
reach the final report or produce the specific diagnostic recorded in
the [timing decisions](VHDL2008StandardVsGHDL.md#timed-simulation).
The regular `lake test` run checks the same designs without launching GHDL.

Open [AsyncFIFO/Restart.lean](LeanVHDLTest/Examples/LeanFiles/AsyncFIFO/Restart.lean)
in Lean to inspect the two clocks and the FIFO hierarchy. The queue is
full at 14 ns. Reset at 16 ns discards the queued bytes. The next valid
reads return `A5` and `5A` at 39 and 45 ns. The model assumes ideal
digital clocks. This test makes no statement about metastability, reset
recovery time or the collision behavior of a particular FPGA memory.

The [longer FIFO tests](LeanVHDLTest/Simulation/ClockDomains.lean) check
each active edge and the settled outputs 10 ps later. The smallest
nonzero separation between clock transitions is 50 ps. The reader requests
a byte on seven of every thirteen rising edges. The writer holds the next
byte while the queue is full. Absolute transfer counts predict the flags
without wrapping or encoding the pointers. Lean also calculates the final
read time directly from the clock periods and phase. Each transfer can
reach the other side on the third strictly later edge, after two sampling
edges. A write that reuses a RAM location must wait for the corresponding
read to travel back. Both simulators check this prediction for all seven
clock and depth combinations. See the [run record](tests/runs/clock-domains.json).

The [shared memory example](LeanVHDLTest/Examples/LeanFiles/SharedMemory/Contention.lean)
starts two requests at once. Follow `owner`, `ack_a`, `ack_b` and `q_a`
in Infoview. The [arbiter](LeanVHDLTest/Examples/LeanFiles/SharedMemory/Design.lean)
keeps the winner through a stall. On the next tie it grants the other
master. The controller stores eight 32-bit words. Its service time after a
grant is one plus the word address modulo four, counting only unstalled
edges. A reset on the completion edge cancels the write. Previously
committed memory survives.

For the [four generated schedules](LeanVHDLTest/Simulation/SharedMemory/Bench.lean),
a [Lean model](LeanVHDLTest/Simulation/SharedMemory/Model.lean) predicts
the absolute completion edge by skipping paused edges. It uses integer
masks to calculate byte writes. The VHDL implementation counts down and
assigns individual slices. The bench drives requests on the falling edge
and checks bus ownership, both acknowledgements and both output words
1 ns after every rising edge. This checks 359 edges, 90 completions and
two cancellations. The [five results](tests/GHDL/SharedMemory.md) include
the interactive example separately. Use the same `scheduling --verify`
command above to reproduce them.

In [Pipeline/Hazards.lean](LeanVHDLTest/Examples/LeanFiles/Pipeline/Hazards.lean),
watch `stalled` at 55 ns and `taken` at 75 ns. The branch waits one cycle
for a load and then skips two instructions. At 145 ns the processor halts
with 7 in register 5 and 14 in memory at address 3.

For the other eight [processor runs](tests/GHDL/Pipeline.md), a
[sequential interpreter](LeanVHDLTest/Simulation/Pipeline/Model.lean)
executes the program one instruction at a time. It then predicts when
each instruction commits its changes. The first instruction enters execute
on the second rising edge after reset and commits on the fifth. A load
delays its immediate consumer by one cycle. A taken branch delays the next
instruction by two. The stall and branch signals appear at entry to
execute, three edges before the corresponding instruction commits.

The [testbench](LeanVHDLTest/Simulation/Pipeline/Bench.lean) checks
`'active` on all 16 register and memory elements one delta after the
rising edge. This catches missing or extra writes even when the value
stays the same. After 1 ns it checks both banks, the completed instruction
and the control signals. Each program runs for five more edges after halt
to catch stray writes. Use `scheduling --verify` above to reproduce the
[results](tests/runs/pipeline.json). The 261 checked edges include the
interrupted prefix of `resetStore` and exclude the reset edges.

Open [AsyncFIFO/Pause.lean](LeanVHDLTest/Examples/LeanFiles/AsyncFIFO/Pause.lean)
to see the producer fill a queue before the middle clock starts. The
[bridge](LeanVHDLTest/Examples/LeanFiles/AsyncFIFO/Chain.lean) uses the first
FIFO’s registered read output to hold one byte. When the second FIFO accepts
it, the bridge can fetch the next byte on the same edge. If the sink stops,
both four-byte queues and the bridge can hold nine bytes together.

The [timing model](LeanVHDLTest/Simulation/FIFOChain/Model.lean) calculates
the earliest edge for each transfer from clock periods, pauses and capacity.
For example, the fifth write has to wait until the first read has crossed
back through two sampling edges. A simultaneous edge samples the old
pointer. The [bench](LeanVHDLTest/Simulation/FIFOChain/Bench.lean) checks
the write, fetch, send and read times for each of 120 bytes, then checks
the settled bridge occupancy and data. A separate reset test discards
a pending byte with the bridge clock stopped. See the [FIFO results](tests/GHDL/FIFOChain.md).

In [UART/Loopback.lean](LeanVHDLTest/Examples/LeanFiles/UART/Loopback.lean),
the first start bit falls at 8 ns. The transmitter sends eight data bits
least significant first, followed by one high stop bit. The receiver
first samples low at 9 ns. Its stop-bit check takes 76 sample periods
plus two for synchronization, so `valid` rises at 165 ns.

The [UART checks](LeanVHDLTest/Simulation/UART/Frames.lean) compare each
wire bit with the original byte. This catches a reversed bit order even
if the receiver makes the same mistake. Five streams cover coincident
edges, offsets of 10 ps in either direction and receiver periods 3% above
and below nominal. A receiver-only test covers a short low pulse, a bad
stop bit, recovery and mid-frame reset. The [results](tests/GHDL/UART.md)
apply to these digital waveforms. The chosen offsets give no guarantee
about physical clock tolerance or metastability. Use `scheduling --verify`
above to rerun both designs.

For a focused check after changes to generic maps, run the following
with the [pinned GHDL sources](tests/README.md#rerun-the-tests).
The first command verifies the stored results. The second requires
Verilator and a C++ compiler and runs separately from the report generator.

```sh
LEAN_NUM_THREADS=2 python3 tools/test_reports.py rtl --verify
LEAN_NUM_THREADS=2 lake exe ghdl_tests synthesis --filter window
```

The [synthesis test](LeanVHDLTest/CircuitIR/Synthesis.lean) routes a
four-bit word through two constrained generic package instances with
opposite index directions. All 16 outputs must equal the input bits in
reverse order. The [comparison driver](LeanVHDLTest/Differential/Synthesis.lean)
checks LeanVHDL simulation, GHDL, both CircuitIR variants, and flat and
optimized hierarchical Verilog in Verilator. The CLI and embedded API
must emit identical Verilog for each mode.

The report runner defaults to `LEAN_NUM_THREADS=4` and respects an
existing setting. For the same limit when calling Lake directly, use
`LEAN_NUM_THREADS=4 lake test`. External inventories and hierarchy
checks use two workers by default. The groups run sequentially.

The offline commands and the native suite work without GHDL.
For the external inventories use GHDL 6.0.0 and the
[pinned source trees](LeanVHDLTest/Differential/Upstream/README.md#reproducing-the-audit).
The default roots are `notes/upstream/ghdl-6.0.0` and
`notes/upstream/IEEE-1076-Packages-master`. Supply other checkout paths
with `--ghdl-src` and `--ieee-src`. Each root should contain the corresponding
`testsuite` or `testbench` directory. Only use trusted checkouts.

#### Reproduce the published counts

Use the same LeanVHDL checkout as the reports. The [statistics JSON](tests/data/statistics.json)
includes each snapshot's SHA-256 digest and the tool version reported for
that comparison. The following commands need only Python.

```sh
python3 tools/test_reports.py check
python3 tools/test_reports.py stats | cmp - tests/data/statistics.json
python3 -m unittest discover -s tools -p 'test_reports_test.py'
```

For a fresh comparison, use the toolchain in `lean-toolchain`. Checkpoint 19
used Lean 4.37.1, Python 3.9.6 and GHDL 6.0.0 LLVM on macOS arm64.
Other GHDL backends can have different diagnostics and crashes. From the
repository root, populate the input directories once. Skip the two clones
and checkout if the pinned inputs are already present.

```sh
mkdir -p notes/upstream
git clone --branch v6.0.0 --depth 1 https://github.com/ghdl/ghdl.git notes/upstream/ghdl-6.0.0
git clone https://github.com/ieee-sa/IEEE-1076-Packages.git notes/upstream/IEEE-1076-Packages-master
git -C notes/upstream/IEEE-1076-Packages-master checkout 586ebeb9c3fcefd1ac9a07ce749d0e01e678503e
python3 tools/test_reports.py inputs
LEAN_NUM_THREADS=4 python3 tools/test_reports.py all --verify
```

Each upstream run verifies [the input fingerprints](tests/inputs.json)
before starting. The digest covers sorted relative paths and file contents
for every VHDL source and the three Billowitch dispatch manifests. Local
checkout paths and modification times are excluded. Preserve line endings.
A new input revision requires reviewing the source selection and counts.

Use `--verify` with any one of `native`, `local`, `ghdl` or `ieee` for a
smaller rerun. Raw measurements go to `.lake/test-results/<group>-run.json`.
They include command arguments, tool versions, thread limit, exit codes and
elapsed seconds. These files can contain local paths. Timing includes
the build work requested by each command and varies with the Lake cache
and machine load. The driver copies the comparison executable and simulator
to the same temporary directory before running an external suite so an
editor rebuild cannot replace them during a run.

The [checkpoint 19 run record](tests/runs/checkpoint19.json) preserves
the measured seconds per command, environment and digest of the statistics
file. The audit overlapped independent groups. A rebuild interrupted
two numeric configurations and two configuration probes. We repeated
the entire 271-row NUMERIC_STD set and all ten configuration probes.
We also repeated the full IEEE coverage group after fixing fixed-point
reads and the paired file tests after fixing dynamic destinations. No
timeout or runner error counts as a VHDL result.

`lake test` and `lake exe ghdl_tests` save complete runs as
`.lake/test-results/native.json` and `.lake/test-results/local.json`.
Add `--reuse` to the generator's `native` or `local` command to publish
that last complete run without repeating it. A failed or filtered run
leaves the previous complete snapshot in place. Check the exit status
before reusing a result. CI runs `check --reuse` after `lake test` to
compare the new native snapshot and verify all tables. CI does not
require upstream checkouts or GHDL.

The upstream commands retain the raw TSV inventories and worker JSON
under `.lake/test-results/`. TSV diagnostics may include local paths.
The generator keeps portable outcomes and short diagnostic excerpts
in `tests/data/`. It verifies the pinned inventory sizes and rejects
duplicate cases, unexpected tool failures and unreviewed local differences
before publishing. Both `ieee` and `all` refresh the
[additional IEEE benches](tests/IEEE/exploratory.md). The generator
checks the 39 source files against the three support packages and the
primary comparison for each bench. The additional `test_fixed3` probe
excludes the file process. Its result cannot replace the full run.

The Billowitch [file analysis](tests/VESTs/file-io.md) and
[paired execution](tests/VESTs/file-execution.md) reports cover the same
182 manifest entries. Each of the 89 consumers receives its most recent
producer's file. The other four writers have no enabled reader. Each simulator
uses its own representation. These checks cover VHDL record transfer within
each simulator and make no claim of binary interoperability.

The [local storage comparisons](tests/GHDL/Storage.md) also check the
scoreboard's named TEXT output and standard output against the same three
records. The native suite separately dereferences a dangling alias to check
the simulator's lifetime diagnostic. A deallocated object has no portable
value to compare with a second implementation.

To investigate a single coverage result, run
`lake exe ghdl_tests upstream exploratory "$ieee_src/testbench" --filter test_fixed`
with `ieee_src` set to the pinned IEEE source directory. Use the exact
file stem. A filtered run prints its result and leaves the full JSON
snapshot unchanged.

The [GHDL crash report](tests/GHDL/Crashes.md) collects rows marked
`crash` in upstream inventories. Local comparisons distinguish a
`Compiler crash`, an `Executable abort` and a reported internal
`Null access` during elaboration. The report counts observations, so
several inputs can point to the same defect. Link failures have their
own result in the suite table.
The generator uses the recorded result for the current run. An annotation
alone cannot add a row. A repaired compiler removes the row on the next
successful refresh. Earlier reports remain in Git.

The execution driver extracts the internal failure before shortening the
diagnostic. This matters when analysis reports legal or ambiguous syntax
before crashing. The importer requires a reviewed failure for each crash.
A timeout or missing executable still stops publication. See
[the VHDL-2008 ledger](VHDL2008StandardVsGHDL.md#local-arrays) for the
separate semantic and simulation controls for null concatenation.

Keep reviewed explanations in [annotations.json](tests/annotations.json)
and the reasoning in [the comparison ledger](VHDL2008StandardVsGHDL.md).
Use `comments` for context that applies even when both tools agree.
Local differences use `suite/test` keys in `bugs` or `notes`. Numbered conformance records can
share a fixture explanation or override it for one record. Upstream issues
use identifiers assigned from the observed failure. A matching result
suppresses the old explanation. A blank bug column leaves responsibility
open unless the notes explain the difference. Update annotations, run
`render`, and review the resulting Markdown and JSON together.

### Project page

The [interactive examples](https://shreyas4991.github.io/LeanVHDL/) use the
same [waveform component](LeanVHDL/Widgets/Viewer.lean) as the Infoview.
[The generator](tools/BuildSite.lean) simulates each quotation once during
the build. The browser receives the code, waveform samples and downloadable
VCD and JSON. To change the circuit and simulate it again, copy the example
into Lean.

The GHDL comparison table uses the [same statistics](tests/data/statistics.json)
as the [test reports](tests/Statistics.md). Each `counts` marker in the
[page template](docs/site/index.html) selects a snapshot by name. The build
checks that the selected reports use the same GHDL version.

After `lake test`, build a preview in a fresh directory. The script downloads
React and React DOM and checks their SHA-256 digests before packaging them.
The browser test needs Chrome on the path or its executable in `CHROME`.

```sh
site=$(mktemp -d)/site
bash tools/build-site.sh "$site"
bash tools/test-site.sh "$site"
python3 -m http.server 8000 --bind 127.0.0.1 --directory "$site"
```

The [native workflow](.github/workflows/ci.yml) builds and checks the page
on pull requests. Only successful runs on `main` publish the tested directory
to GitHub Pages. A manual run on `main` can redeploy it.

### Check the generated imports

[`LeanVHDL.lean`](LeanVHDL.lean) and [`LeanVHDLTest.lean`](LeanVHDLTest.lean)
are generated by [the local import tool](tools/MkAll.lean). Each imports
every Lean module in its directory tree. Keep declarations, documentation
and tests in the corresponding source modules. Inside a library,
import the specific modules a file uses to avoid a cycle through its root.
Consumers can use `import LeanVHDL`.

After adding, moving or removing a module, run `lake exe mk_all` and review
the changed root files. The generator returns a nonzero status
when it updates files. Run the same read-only check as native CI to verify
they are up to date.

```sh
lake exe mk_all --check
```

This checks import coverage. Run `lake build` and `lake test` as well to
compile the imports and exercise the native suites. The test library
includes the optional differential modules. Only the separate
[`ghdl_tests` driver](TestDrivers/Ghdl.lean) runs the comparisons.

### Run one native suite

| Command | What it checks |
| --- | --- |
| [`lake exe frontend_tests`](TestDrivers/Frontend.lean) | Parsing, reconstruction and Lean quotations |
| [`lake exe resolved_core_tests`](TestDrivers/ResolvedCore.lean) | Declaration visibility, scalar semantics, hierarchy and validation |
| [`lake exe semantic_tests`](TestDrivers/Semantic.lean) | Types, expressions, overloads, bounds and physical units |
| [`lake exe behavior_tests`](TestDrivers/Behavior.lean) | Analysis of processes, subprograms, waits and assignments |
| [`lake exe concurrent_tests`](TestDrivers/Concurrent.lean) | Elaboration of instances, generates, ports and drivers |
| [`lake exe netlist_tests`](TestDrivers/Netlist.lean) | Combinational evaluation, storage inference, circuit execution and Verilog export |

### Run one simulation suite

Build the test module, then call its `run` function. For example, these
commands exercise implicit signals and postponed execution.

```sh
lake build LeanVHDLTest.Simulation.Scheduling
lake env lean --stdin <<'LEAN'
import LeanVHDLTest.Simulation.Scheduling

#eval LeanVHDLTest.SchedulingTests.run
LEAN
```

In the editor, put the `import` and `#eval` lines in a Lean file instead.
To select another suite, replace the module name in both commands and
use the corresponding function.

| Test module | Function | Coverage |
| --- | --- | --- |
| [Time](LeanVHDLTest/Simulation/Time.lean) | `LeanVHDLTest.TimeTests.run` | Unit conversions and exact durations |
| [Scalar](LeanVHDLTest/Simulation/Scalar.lean) | `LeanVHDLTest.SimulationTests.run` | Timed assignments, deltas, waits, loops and procedures |
| [CommandLine](LeanVHDLTest/Simulation/CommandLine.lean) | `LeanVHDLTest.CommandLineTests.run` | Clocked file simulation, command status, source parity and streamed or saved traces. Run `lake build leanvhdl` first when testing this suite alone. |
| [Clocked](LeanVHDLTest/Simulation/Clocked.lean) | `LeanVHDLTest.ClockedTests.run` | Clock edges, signal history and resolution |
| [Delay](LeanVHDLTest/Simulation/Delay.lean) | `LeanVHDLTest.DelayTests.run` | Pulse rejection, cancellation and driver queues |
| [Scheduling](LeanVHDLTest/Simulation/Scheduling.lean) | `LeanVHDLTest.SchedulingTests.run` | Attribute timers, postponed execution and diagnostics |
| [Numeric](LeanVHDLTest/Standard/Numeric.lean) | `LeanVHDLTest.StandardNumeric.run` | All 256 four-bit pairs, wide arithmetic, named associations, bounds, signed I/O and severity handling |
| [Numeric families](LeanVHDLTest/Standard/NumericFamilies.lean) | `LeanVHDLTest.NumericFamilies.run` | Two-valued arithmetic, unsigned wrappers, context visibility, mixed-family rejection, diagnostics and the accumulator trace |
| [Fixed point](LeanVHDLTest/Standard/Fixed.lean) | `LeanVHDLTest.FixedTests.run` | Arithmetic, independent rounding checks, custom packages, diagnostics, TEXTIO, waveform and VCD |
| [Real and complex math](LeanVHDLTest/Standard/Math.lean) | `LeanVHDLTest.MathTests.run` | Elementary functions, independent seed recurrence, complex records, domain errors and quadrature |
| [Floating point](LeanVHDLTest/Standard/Floating.lean) | `LeanVHDLTest.FloatingTests.run` | All finite seven-bit pairs for addition, subtraction and multiplication, plus ten VHDL benches |
| [IEEE logic](LeanVHDLTest/Standard/Logic.lean) | `LeanVHDLTest.StandardLogic.run` | All 81 ordered pairs, operators, edge detection, resolution, vector conversions and IEEE streams |
| [Object storage](LeanVHDLTest/Simulation/Storage.lean) | `LeanVHDLTest.StorageTests.run` | Access identity, file operations and protected object lifetimes |
| [TEXTIO](LeanVHDLTest/Standard/TextIO.lean) | `LeanVHDLTest.StandardTextIO.run` | Stream isolation, aliases, field conversion, failures and output order |
| [Export](LeanVHDLTest/Simulation/Export.lean) | `LeanVHDLTest.ExportTests.run` | Settled VCD histories, exact JSON, vector ranges and Infoview file creation |
| [Comparison](LeanVHDLTest/Simulation/Comparison.lean) | `LeanVHDLTest.ComparisonTests.run` | Delta-only pulses, synthetic VCD data and timed comparison rules |
| [Messages](LeanVHDLTest/Simulation/Messages.lean) | `LeanVHDLTest.MessageTests.run` | Assertions, reports, source locations, threshold stops and wait predicates |
| [Termination](LeanVHDLTest/Simulation/Termination.lean) | `LeanVHDLTest.TerminationTests.run` | STD.ENV overloads, process isolation, pending events and final delta |
| [Records](LeanVHDLTest/Simulation/Records.lean) | `LeanVHDLTest.RecordTests.run` | Record aggregates, fields, nested updates, subprogram calls and packet buffer readback |
| [Signals](LeanVHDLTest/Simulation/Signals.lean) | `LeanVHDLTest.SignalTests.run` | Composite signal routing, resolution groups, dynamic destinations, ports and sparse waveform rows |
| [Aggregates](LeanVHDLTest/Simulation/Aggregates.lean) | `LeanVHDLTest.AggregateTests.run` | Matrix construction, dynamic bounds, aggregate targets and Gray code readback |
| [Arrays](LeanVHDLTest/Simulation/Arrays.lean) | `LeanVHDLTest.ArrayTests.run` | Matrix indexing, nested arrays, static slices, copy-back, bounds and scratchpad readback |
| [Sequential](LeanVHDLTest/Simulation/Sequential.lean) | `LeanVHDLTest.SequentialTests.run` | Local state, case choices, functions, procedures, loops and copy-back |
| [Viewer](LeanVHDLTest/Simulation/Viewer.lean) | `LeanVHDLTest.ViewerTests.run` | Cursors, hidden deltas, hierarchy and source locations |

To check the interactive widget as well, open
[Clock.lean](LeanVHDLTest/Examples/LeanFiles/Clock.lean) in VS Code. Put the
cursor on the first `#trace_vhdl`, measure 10 ns between the first two
rising edges and expand 5 ns. The clock changes in Δ0 and its copy in Δ1.
The native viewer tests exercise the data behind these interactions.

The [schematic tests](LeanVHDLTest/CircuitIR/Schematic.lean) run inside
`lake exe netlist_tests` and `lake test`. The browser test uses the same
pinned React files as the website. Run it from a built checkout with
Chrome on PATH or set `CHROME` to the browser executable.

```sh
tmp=$(mktemp -d)
bash tools/build-site.sh "$tmp/site"
bash tools/test-netlist.sh "$tmp/site"
```

The browser host records source and save requests. Native tests exercise
the corresponding location data, file contents and overwrite checks.
The [full adder](LeanVHDLTest/Examples/LeanFiles/FullAdder.lean) provides
an editor check. Open either child and select XOR, then click **Source**.
Both should reveal the sum assignment in `HalfAdder.lean`.

### Check a VHDL file

The standalone drivers can check a design at different stages. Try the
[half adder](LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl) first.

```sh
file=LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl
lake exe behavior_tests --check "$file"
lake exe concurrent_tests --check half_adder "$file"
lake exe netlist_tests --eval half_adder 11 "$file"
```

The first two commands should print `accept`. The hierarchy check also
prints `entities=1 generates=0 processes=2`. The last command prints `01`.
For scripted checks, inspect the output of `--check` because a rejected
design can print `reject` and still return status zero. The behavior driver
checks each file independently. The concurrent driver takes a top entity
followed by all files in analysis order.

### Check an additional standard library

The [source suite](LeanVHDLTest/Standard/Sources.lean) always checks the
bundled quotations. To check a second source tree, replace the path below
with a directory containing both `std/v08` and `ieee2008`.

```sh
lake test -- --stdlib /path/to/sources
```

Each directory must contain at least one `.vhd` or `.vhdl` file directly
inside it. After the native suites finish, the driver parses the external
files and checks that it can reconstruct their source text. The final count
applies to the external files. Omitting the path runs only the default suite.

### Optional NVC comparisons

With GHDL and [NVC](https://www.nickg.me.uk/nvc/) on PATH, run the shared
fixtures serially from the repository root.

```sh
LEAN_NUM_THREADS=2 python3 tools/test_reports.py nvc --verify
```

Omit `--verify` to update [the JSON snapshot](tests/data/nvc.json) and
[the comparison tables](tests/NVC/README.md). The [Lean driver](TestDrivers/Nvc.lean)
also runs on its own with `lake exe nvc_tests` and writes only
`.lake/test-results/nvc.json`. Use `python3 tools/test_reports.py nvc --reuse`
to publish that complete run after reviewing it. The two reference tools use fresh WORK
libraries per test. GHDL uses `--std=08` and NVC uses `--std=2008`.
The analysis tests stop before elaboration. The simulation tests stop at
severity error and check the completion report or the ordered samples.
A timeout or an unexpected GHDL failure stops publication.

The [differences table](tests/NVC/Differences.md) compares GHDL and NVC
directly. A shared error can still differ from the native observation.
The same tests appear elsewhere, so the three-way results have their own
counts and stay outside `all`. Only the `nvc` command requires NVC.

### Optional GHDL comparisons

The [upstream audit](LeanVHDLTest/Differential/Upstream/README.md) runs
against local copies of GHDL's testsuite and the IEEE-SA package tests.
Its separate commands produce a row for each input or test configuration.
Only the [reduced regressions](LeanVHDLTest/Upstream) run in `lake test`.
The comparison [ledger](VHDL2008StandardVsGHDL.md#upstream-test-suites)
records the decisions and remaining gaps.

The full comparison command also runs the [analysis cases](LeanVHDLTest/Upstream/Analysis.lean)
from `lake test` against GHDL. Both this group and the external replay use
LeanVHDL's `--strict-bounds` policy and GHDL's `-Werror=runtime-error`.
The [bounds example](CompilationPipeline.md#bounds-during-analysis-and-execution)
explains when normal simulation defers a check until execution.

For each implementation checkpoint, run a live comparison against GHDL
for the affected behavior. Reduce any mismatch to a fixture, identify its
cause and record the results and decision in
[VHDL2008StandardVsGHDL.md](VHDL2008StandardVsGHDL.md). The library,
default build and native tests work without GHDL.

With `ghdl` on PATH, run the eleven comparison suites together or select one.
The [comparison driver](TestDrivers/Ghdl.lean) prints the GHDL version and backend and
returns a nonzero status for a missing tool, invalid arguments or a failed
comparison.

```sh
lake exe ghdl_tests
```

| Command | Compared results |
| --- | --- |
| [`lake exe ghdl_tests scalar`](LeanVHDLTest/Differential/Scalar.lean) | IEEE 1164 truth tables and driver resolution |
| [`lake exe ghdl_tests numeric`](LeanVHDLTest/Differential/Numeric.lean) | Both numeric families and unsigned wrappers, named associations, stream records, warnings and errors |
| [`lake exe ghdl_tests fixed`](LeanVHDLTest/Differential/Fixed.lean) | Signed and unsigned format sweeps, mixed operands, REAL conversions and nine-state logic |
| [`lake exe ghdl_tests math`](LeanVHDLTest/Differential/Math.lean) | Accuracy assertions, seeds, report times and domain diagnostics |
| [`lake exe ghdl_tests float`](LeanVHDLTest/Differential/Floating.lean) | All seven-bit patterns and pairs, mixed formats, guard counts, rounding directions, binary32 and binary128 |
| [`lake exe ghdl_tests audit`](LeanVHDLTest/Differential/Audit.lean) | Mixed widths, scalar overloads, all logic levels, shifts, array order, physical arithmetic, TEXTIO and attribute expiry |
| [`lake exe ghdl_tests semantic`](LeanVHDLTest/Differential/Declarations.lean) | Acceptance of declarations |
| [`lake exe ghdl_tests behavior`](LeanVHDLTest/Differential/Behavior.lean) | Acceptance of processes and subprograms |
| [`lake exe ghdl_tests concurrent`](LeanVHDLTest/Differential/Hierarchy.lean) | Acceptance and hierarchy counts |
| [`lake exe ghdl_tests netlist`](LeanVHDLTest/Differential/Netlist.lean) | Settled output vectors from the CLI and a GHDL testbench |
| [`lake exe ghdl_tests synthesis`](LeanVHDLTest/Differential/Synthesis.lean) | VHDL simulation in Lean and GHDL, CircuitIR execution and Verilog simulation in Verilator. Requires Verilator with timing support and a C++ toolchain. |
| [`lake exe ghdl_tests timed`](LeanVHDLTest/Differential/Timed.lean) | Settled initial values and physical transitions on every displayed channel in 19 testbenches |

The `audit` command runs 22 [array simulations](LeanVHDLTest/Simulation/Arrays.lean),
24 [record cases](LeanVHDLTest/Simulation/Records.lean), 34 [aggregate cases](LeanVHDLTest/Simulation/Aggregates.lean),
18 [signal cases](LeanVHDLTest/Simulation/Signals.lean),
28 [generic and subprogram cases](LeanVHDLTest/Simulation/Generics.lean) plus
38 [binding and execution cases](LeanVHDLTest/Simulation/Subprograms.lean). The
[comparison rules](LeanVHDLTest/Differential/README.md#composite-and-subprogram-comparison-rules)
distinguish expected errors from GHDL failures. Use
`lake exe ghdl_tests timed --filter "lane selector"` to compare all 14
waveforms in that example.

The [boundary audit](VHDL2008StandardVsGHDL.md#boundary-audit) contains
64 designs. It checks 15 small native examples, four timing controls,
four null-vector probes and 41 generated sweeps. The 6,487 sweep records
include 1,480 mixed-width pairs, 2,432 shifts and resizes, 1,530
scalar/vector pairs, 324 logic-state
pairs, 666 integer pairs and 55 physical scaling cases. Each record
contains multiple results. Counts refer to records, so they do not
measure language coverage.

To narrow the [hierarchy fixtures](LeanVHDLTest/Differential/HierarchyCases.lean),
pass a case-sensitive substring of a fixture label. The default is two
parallel jobs. The upstream inventories also use two workers. A filter that matches no cases fails the run.

```sh
lake exe ghdl_tests concurrent --filter "configuration" --jobs 2
```

The timed suite accepts the same substring filter. For example, compare
the two postponed observers and then the shared bus with its child ports.

```sh
lake exe ghdl_tests timed --filter postponed
lake exe ghdl_tests timed --filter "shared bus"
```

The [timed comparison rules](LeanVHDLTest/Differential/README.md#timed-comparison-rules)
explain how the runner matches signals and handles
[documented differences](VHDL2008StandardVsGHDL.md#timed-simulation).
The VCD file shows the last value at a physical time. At 17 fs the
[glitch fixture](LeanVHDLTest/Examples/LeanFiles/Scheduling/Glitch.lean)
raises `pulse` in Δ1 and lowers it in Δ2. The settled history stays low.
The native suite checks both changes independently of GHDL.

To run all eleven suites on GitHub, select **Actions → GHDL comparisons → Run workflow**.
The [manual workflow](.github/workflows/ghdl.yml) installs GHDL 6.0.0
with the mcode backend.
