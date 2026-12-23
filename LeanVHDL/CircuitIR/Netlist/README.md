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
  shifts and rotates. Use `to_integer` on an unsigned vector to drive a
  barrel shifter. A signed resize preserves the sign when narrowing.
  Arithmetic wraps to its result width. Comparisons retain the full
  integer operand even if it exceeds the range of the other operand.
* Hierarchy, generic specialization, generated instances, port aliases
  and combinational input expressions.
* Concurrent assignments, processes, conditional branches, case values
  and bounded static FOR loops. Assignments to local variables, including
  elements, slices and fields, take effect immediately. Signal assignments
  become visible after the process runs.
* Nonrecursive pure functions and combinational procedures. Function
  branches must agree about returning and return equal widths. Variable
  formals copy back on return. Whole signal formals drive the actual signal.
  Protected calls and copy-out conversions are unsupported.
* Transparent latches and rising or falling edge flip-flops, with enables,
  synchronous resets and constant asynchronous reset values.
* Indexed signal arrays with unsigned addresses, including registered reads
  and writes and continuous reads. See [Indexed storage](#indexed-storage).
* Full products, quotients, remainders and moduli on signed and unsigned
  words. See [Word operations](#word-operations).

## Indexed storage

The [bank fixture](../../../LeanVHDLTest/CircuitIR/Synthesis.lean) uses
`ram(to_integer(unsigned(address)))`. An address of width k must select
exactly the indices 0 through 2ᵏ − 1. Both range directions work. The
extractor decodes the index into one write enable per row and selects
the requested word with a mux. An edge-triggered process therefore
produces a register bank. Reading the signal on the same edge as a write
returns the old word. A concurrent read sees the new word after settling.

This implementation scales with the number of array elements. It does
not infer dedicated RAM blocks, stateful process variables, arbitrary
integer addresses or multi-driver memories.

## Word operations

[`WordSpec`](Word.lean) stores the signedness, bit positions and literals
of each operand. A product has the sum of the input widths. A quotient
has the dividend width. REM and MOD use the divisor width. Division
truncates toward zero. REM takes the dividend's sign and MOD the divisor's.
Operands can be computed expressions such as `(a + 1) * (b + 1)`.
For scalar division operands outside the vector range, use explicitly
sized vectors. Dynamic integer conversions must fit the declared subtype.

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

Use explicit fixed-point words for mixed arithmetic. Dynamic REAL values,
ascending fixed-point arrays and general fixed-point math functions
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
precedes the edge in an IF/ELSIF and assigns every clocked bit. Clocks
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

Extraction rejects multiple drivers, incomplete sensitivity lists, inout
ports, combinational loops, transparent feedback paths, unsupported indices,
stateful variables, unbound components and unsupported processes. A clocked
feedback path is legal. The transparent-path check is conservative even
when two latch enables might be mutually exclusive. The result is generic
RTL without a physical timing model.

## Connection API

* `Program.named?` looks up a hierarchical name. `Program.net?` looks up
  an elaborated scalar signal leaf.
* `Checked.connected` shows that each port association shares a net with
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

The default is flat. With `(hierarchical := true)`, each elaborated
entity gets its own specialized module. Only the top retains its public
port names. Internal module ports carry the checked nets crossing the
boundary. Repeated children can therefore have different generic values.
The [partitioner](Hierarchy.lean) keeps blocks and generate scopes in the
enclosing entity.

Use `(optimize := true)` independently to simplify constants, double
inversions and constant muxes. [`Formula.sample_simplify`](Optimize.lean)
proves that each rewritten equation returns the same bit, including X.
[`Machine.runOptimized_eq`](Machine.lean) lifts that result to every
finite sequence of samples. The theorem covers these CircuitIR rewrites.
VHDL extraction, partitioning and Verilog emission have separate tests.

The module exposes scalar wires in VHDL declaration order, including
interleaved inputs and outputs. A port named `b : bit_vector(5 downto 4)`
becomes `b__0` for index 5 and `b__1` for index 4. Each further selection
adds its own ordinal. Ordinary ASCII names keep their spelling. A reserved
name such as `wire` becomes `_vhdl_wire`. Extended and non-ASCII names use
`_ext_` followed by underscore-separated decimal character codes.

The module has one copy of each driving equation. Child port aliases use the
same net. Gates feed internal wires or outputs directly. Equality becomes
XNOR and inequality becomes XOR on binary inputs. A mux uses a conditional
continuous assignment. The module makes no claim about X or Z inputs.

Export rejects explicit `after` delays, transport, rejection times, converted
port connections and undriven nets supplied by initial values. A static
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
It suppresses the Verilator LATCH warning only on the intentional latch
fixture. These are sample comparisons, without a formal equivalence proof.
