<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Combinational and sequential circuits

`Netlist.Machine.compile files top` extracts a binary circuit from VHDL.
Use `machine.runBits ["00", "01", "11"]` to apply successive input vectors
and `machine.toVerilog` to export the same gates and storage elements.
The [D latch](../../../LeanVHDLTest/Examples/LeanFiles/Latch.lean) shows the
Verilog and the original VHDL simulation in Infoview.
Open [Synthesis.lean](../../../LeanVHDLTest/Examples/LeanFiles/Synthesis.lean)
and place the cursor on a `#synth_vhdl` command for more examples.

`Netlist.compileSources` returns a `Checked` value for supported combinational
designs. Its `program` retains the elaborated hierarchy, signal aliases,
source assignments and a list of gates in dependency order.

Each gate records the original component and process. The fields
`gate.expression.info pin` and `gate.output` identify the input and output
leaves. The assignments retain the source `after` expressions, evaluated
delays in femtoseconds, delay modes and rejection annotations. The evaluator
computes settled values independently of these annotations.

## Supported extraction

* Boolean, bit and strong binary std_logic leaves, including vectors,
  records, aggregates, static indices and slices, and concatenation.
* Bitwise gates, reductions, equality and muxes. Signed and unsigned
  vectors support addition, subtraction, ordering, resize, extrema,
  shifts and rotates. Signed operator counts can reverse the direction.
  Use `to_integer` on an unsigned vector for a natural shift count. A signed resize preserves the sign when narrowing.
  Arithmetic wraps to its result width. Comparisons retain the full
  integer operand even if it exceeds the range of the other operand.
* Hierarchy, generic specialization, generated instances, port aliases
  and combinational input expressions.
* Concurrent assignments, processes, conditional branches, case values
  and bounded static FOR loops. Assignments to local variables, including
  elements, slices and fields, take effect immediately. Signal assignments
  become visible after the process runs.
* INTEGER uses 32 signed bits. Arithmetic assumes valid VHDL inputs,
  subtype constraints and results in range. Hardware does not raise
  the simulator's runtime range errors.
* Nonrecursive pure functions and combinational procedures. Function
  paths must all return equal widths. Early returns retain their own
  variable and signal snapshots. Variable formals support output conversions.
  Indexed signal formals use the actual lanes in formal order.
* Stateful process variables, including slices and indexed elements.
  An assignment changes the variable immediately. A signal assignment
  becomes visible after the process suspends.
* Transparent latches and rising or falling edge flip-flops, with enables,
  synchronous resets and constant asynchronous reset values.
* Indexed arrays and constant tables with registered or continuous reads.
  See [Indexed storage](#indexed-storage).
* Full products, quotients, remainders and moduli on signed and unsigned
  words. See [Word operations](#word-operations).

## Indexed storage

The [bank fixture](../../../LeanVHDLTest/CircuitIR/Synthesis.lean) uses
`ram(to_integer(unsigned(address)))`. An unsigned address of width k
ranges from 0 to 2ᵏ − 1. Signed addresses, constrained integer indices,
constant offsets, reversed addressing and positive moduli on natural
addresses can select different ranges. The compiler checks that the
whole address domain fits. Both array directions work. Invalid codes
must be excluded by the address expression or subtype.

A clocked signal array reads the old word on a simultaneous write.
A process variable forwards the new word immediately. A conditional
output assignment implements hold on a write. Two writes to the same
word in a single process use statement order. Independent processes
may read a common memory. Multiple drivers of one bit are rejected.

[`Machine.memories`](Banks.lean) exposes the word geometry, original
bounds, clock and decoded write equations. The Verilog backend emits
arrays for common-clock banks and shares constant ROM tables. Size still
grows with the number of decoded rows. A specific FPGA block RAM or
ASIC memory macro requires a later technology mapping step.

## Enumerated controllers

The default state code is the binary literal position. Use
`#synth_vhdl source (encoding := .oneHot)` or the CLI flag `--one-hot`
to allocate one bit per literal. The first literal occupies the leftmost
lane. All enumerated input codes must be valid. `Machine.stateRegisters`
exposes the codes, next-state equations and reset values. See the
[controller examples](../../../LeanVHDLTest/Examples/LeanFiles/Controller.lean).

## Word operations

[`WordSpec`](Word.lean) stores the signedness, bit positions and literals
of each operand. A product has the sum of the input widths. A quotient
has the dividend width. REM and MOD use the divisor width. Division
truncates toward zero. REM takes the dividend's sign and MOD the divisor's.
Operands can be computed expressions such as `(a + 1) * (b + 1)`.
For a mixed division the scalar retains its magnitude through the
intermediate calculation. A scalar denominator outside the vector
range gives a zero quotient as specified by NUMERIC_STD. Dynamic integer conversions must fit the declared subtype.

A literal zero divisor fails extraction. A dynamic zero divisor makes
the affected word unknown in `Machine.runBits` and `Program.evalBits`.
The Boolean function `Program.eval` has no unknown value. Its arithmetic
contract assumes every evaluated divisor is nonzero. Use VHDL simulation
for the IEEE package's assertion diagnostics. Guard a divider input before
relying on a hardware result.

## Fixed-point datapaths

The [fixed-point lowerer](FixedPoint.lean) uses the exponents on descending
SFIXED and UFIXED operands. It aligns binary points for sums, differences
and comparisons. Products retain the full width of both inputs. Resizing
uses the package's overflow and rounding settings, with explicit style
arguments taking precedence. A logic vector passed to `to_sfixed` or
`to_ufixed` supplies the exact bit pattern at the requested width.
The [quantizer test](../../../LeanVHDLTest/CircuitIR/Synthesis.lean)
checks saturation, wraparound, truncation and ties to even.

Mixed arithmetic accepts integer operands and static REAL constants.
Use ascending or descending logic vectors for positional conversion.
The embedded fixed-point package requires descending ranges for numeric
operations. Synthesis diagnoses an invalid direction instead of discarding
the package error. Dynamic REAL and general transcendental functions
are outside this synthesis subset.

## State and sample order

A branch that omits an assignment retains that bit. In a level-sensitive
process this infers a transparent latch. For example, `if en = '1' then
q <= d; end if;` opens the latch while `en` is high. The concurrent form
`q <= d when en = '0' else q;` opens it while `en` is low. Assigning every
bit on every path instead gives combinational logic. Inside an edge test,
the same omitted assignment gives a clock enable.

Use `rising_edge(clk)`, `falling_edge(clk)`, a matching event and level
test, or a leading `wait until` with an edge test. An asynchronous reset
precedes the edge in an IF/ELSIF. Each bit assigned there has a constant
reset value. Other bits hold while reset is asserted. A clock enable can
also be conjoined with the edge test. Clocks
and asynchronous resets must resolve to external input nets. An explicit
sensitivity list must include the trigger signals. For level-sensitive
logic it must include the data and enable dependencies.

Each call to [`Machine.runBits`](Machine.lean) starts at power-up. Inputs
and outputs each follow their own flattened port order. The first vector
sets the clock levels. For each vector, transparent paths and asynchronous
resets settle, all active edges sample the same pre-edge state, then outputs
settle again. Change control, data and clock on separate samples and allow
setup and hold time. A binary initial value seeds a storage cell. Otherwise
its state starts unknown and may appear as X until loaded or reset. Use
`#trace_vhdl` for VHDL delta cycles, delays and nine-valued logic.

Extraction rejects multiple drivers, incomplete sensitivity lists, external
bidirectional pins, combinational loops, unsupported indices, unbound components
and unsupported processes. A clocked feedback path is legal. Opposite
levels of an external enable can break a cycle through transparent latches.
The checker requires an acyclic network in each phase and rejects cycles
it cannot resolve within the control-splitting budget. The result is generic
RTL without a physical timing model.

## Connection API

* `Program.named?` looks up a hierarchical name. `Program.net?` looks up
  the first physical wire of an elaborated scalar signal leaf.
  `Lowering.lanes` returns all wires of a multi-bit encoding. Pass
  `(read := true)` to select the effective value on a converted INOUT.
* `Checked.connected` shows that each direct connection shares a net with
  its actual. `Program.Connected.symm`, `trans` and `net_eq` let a proof
  follow aliases across the hierarchy.
* `Program.initialize` supplies top-level inputs and constant seeds.
  `Gate.gather` and `Gate.write` describe the wiring for one gate.
  `Program.project` selects the top-level outputs.
* `Program.eval` accepts Boolean values indexed by the input ports.
  `Program.evalBits` accepts a string of bits and checks its length and
  alphabet before evaluation.

## Structural Verilog

Call [`machine.toVerilog`](Verilog.lean) for a circuit with storage or
`checked.toVerilog` for a combinational network. The result retains diagnostic origins on failure.
`Netlist.synthesizeFiles` handles analysis and formats those diagnostics for
the [Lean and CLI entry points](../../../ImplementationNotes.md#exporting-structural-verilog).

The default flattens unprotected instances into one module. With `(hierarchical := true)`, the
[partitioner](Hierarchy.lean) keeps entity boundaries. Blocks, component
interfaces and generate scopes belong to the enclosing module. Selective
flattening with `(flatten := ["first", "second.u"])` inlines just those two
boundaries. Retained descendants move to the nearest surviving ancestor.
Selections use source paths before any boundaries are removed.

[Hierarchical ports](Interface.lean) use their VHDL names. A vector
`b : bit_vector(5 downto 4)` becomes `[5:4] b`. Ascending and singleton
ranges retain both endpoints. A record field `payload.data` becomes
`payload__data`. Nested arrays use ordinal suffixes for outer dimensions.
A scalar with a multi-bit encoding uses a descending packed range.
Associations follow left-to-right position, including when range directions
differ. The [linker](Links.lean) adds private ports for package signals
crossing entity boundaries.

The [module emitter](Modules.lean) keeps instance labels and adds suffixes
such as `__2` to disambiguate repeated labels. Matching entity, architecture,
generic values and local Verilog definitions share a module. A shared
definition still creates separate registers, latches and memories in each
instance. Different specializations get separate module names.

### Structural preservation and optimization

The [preservation pass](Preserve.lean) runs before optimization and
flattening. `dont_touch` on an entity, architecture or instance label
retains the selected subtree. Directive names `keep`, `preserve` and
`keep_hierarchy` use the same conservative protection policy in LeanVHDL.
A protected signal retains its driver and upstream combinational logic.
A directive on a concurrent assignment label protects all its driven bits.
During optimization, chains of two or more explicit single-stage inverter
or buffer assignments are also retained. Use explicit constraints for
other shapes, including nested expressions such as `not (not d)`.

See [attribute placement](../../../ImplementationNotes.md#preserving-a-whole-module-or-a-delay-line)
and the [example](../../../LeanVHDLTest/Examples/LeanFiles/DelayLine.lean).
The guarantee applies to extracted RTL. Source expressions may already
have been lowered to different equations, and downstream tools can interpret
attributes differently. The backend emits `keep` and `dont_touch` on
protected stages and `keep_hierarchy` and `dont_touch` on protected modules
and instances. Verify actual cells and delay in the target flow.

With `(optimize := true)`, the [specialization pass](Specialize.lean)
propagates constants through the scheduled gates, including aliased ports.
The [simplifier](Optimize.lean) folds literals, double inversions,
idempotent gates, muxes and fully determined arithmetic. The [sharing
pass](Sharing.lean) forwards copies and reuses equivalent single gates
within each retained module. A later equation can then simplify further.
The reverse walk removes unobserved equations. The emitter can also reuse
nested expressions. Protected stages bypass these transformations.
All storage bits remain.

[`Formula.sample_simplify`](Optimize.lean) proves local simplification
preserves the result, including X. [`Machine.runOptimized_eq`](Machine.lean)
lifts local rewrites to finite histories. [`Formula.sample_specialize`](Specialize.lean)
requires valid constant facts, [`Formula.sample_rewriteReads`](Sharing.lean)
requires equal replacement values and [`Optimization.prune_eq`](Liveness.lean)
requires a dependency-closed live set. The export tests check the combined
pipeline and resulting Verilog.

The flat module exposes scalar wires in VHDL declaration order, including
interleaved inputs and outputs. A port named `b : bit_vector(5 downto 4)`
becomes `b__0` for index 5 and `b__1` for index 4. Each further selection
adds its own ordinal. Ordinary ASCII names keep their spelling. A reserved
name such as `wire` becomes `_vhdl_wire`. Extended and non-ASCII names use
`_ext_` followed by underscore-separated decimal character codes.

The module has one copy of each driving equation. Child port aliases use the
same net. Gates feed internal wires or outputs directly. Equality becomes
XNOR and inequality becomes XOR on binary inputs. A mux uses a conditional
continuous assignment. The module makes no claim about X or Z inputs.

[Port conversions](PortConversions.lean) become combinational logic in
the parent. This covers supported pure functions and type conversions
on inputs, outputs, buffers and single-driver internal bidirectional
ports. The [examples](../../../LeanVHDLTest/CircuitIR/Synthesis/PortConversions.lean)
include a slice reduced to one bit and a register with an inverted output.

A converted `inout` can read a different value from the one it drives.
Hierarchical Verilog exposes the driving value as a child output.
The linker routes the effective value back on private inputs where needed.
This representation requires a single driver. The separate
[resolved circuit model](../Resolved/README.md) handles external bidirectional
pins, tri-state buses and multiple IEEE drivers with direct port maps.

Export rejects explicit `after` delays, transport, rejection times and
undriven nets supplied by initial values. A static
whole-port input association such as `port map ('1', q)` supplies an explicit
constant driver. For a local constant output, use a concurrent assignment.
A private Verilog register drives each storage output. A latch uses a
conditional assignment in `always @*`. Flip-flops use nonblocking writes
on the selected clock edge and optional reset edge. Binary initial values
become register initializers. Check whether the target technology honors
these initializers and supply an explicit reset where needed.

## Validation and scope

Use `compilePaths` to read VHDL files in analysis order and `Program.evalBits` to
apply a binary vector. For example, from the project root run

```sh
lake exe leanvhdl eval half_adder 11 LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl
lake exe netlist_tests
```

The tests exercise gate order, hierarchy, aliases, arrays,
generic constants, muxes, file input, bit ordering and rejection cases.
The [Verilog checks](../../../LeanVHDLTest/CircuitIR/Verilog.lean) cover
the emitted module, names, primitive gates and synthesis diagnostics.
[Optional comparisons](../../../LeanVHDLTest/Differential/README.md) check the same evaluator
against settled GHDL outputs.

Run `lake exe ghdl_tests synthesis` with GHDL and Verilator installed to
compare the VHDL simulator, extracted machine, GHDL and exported Verilog
on the [same vectors](../../../LeanVHDLTest/CircuitIR/Synthesis.lean).
The harness also checks exact agreement between CLI and embedded output.
The hierarchy fixtures also check separate selective exports. An ascending
range warning is allowed on the register pair's `[4:5]` field.
Verilator latch diagnostics are suppressed only on the two explicit
latch fixtures. The two-phase feedback fixture also permits UNOPTFLAT. These are sample comparisons, without a formal equivalence proof.
