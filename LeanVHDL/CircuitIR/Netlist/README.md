<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Extracting a Boolean netlist

`Netlist.compileSources` returns a `Checked` value for supported combinational
designs. Its `program` retains the elaborated hierarchy, signal aliases,
source assignments and a list of gates in dependency order.

Each gate records the original component and process. The fields
`gate.expression.info pin` and `gate.output` identify the input and output
leaves. The assignments retain the source `after` expressions, evaluated
delays in femtoseconds, delay modes and rejection annotations. The evaluator
computes settled values independently of these annotations.

## Supported extraction

* Strong two-state Boolean, bit and std_logic logic: constants, references,
  `not`, `and`, `nand`, `or`, `nor`, `xor`, `xnor`, equality and inequality.
* Single scalar signal assignments and total conditional assignment trees.
  Different branches become multiplexers. Identical data branches retain
  their source timing alternatives.
* Hierarchy, generic specialization, generated instances, named/reordered port
  maps, combinational input expressions and static scalar array/record selections
  already resolved by the frontend.
* Single drivers, explicit combinational sensitivity lists or `process(all)`,
  and source constant/default initial values on undriven Boolean nets.

Clocked state, incomplete assignments, incomplete sensitivity lists, multiple
drivers, inout ports, combinational/state cycles, unknown logic literals, dynamic
delays, multiple transactions, whole-composite assignments, constrained signals
excluding a Boolean value, and other unsupported constructs return diagnostics.
Unsupported processes are not discarded, even if their outputs are unused.
Scalar selection metadata uses `[ordinal:n]` to distinguish ordinal positions
from original VHDL index values; original bounds and direction remain available.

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

Call [`checked.toVerilog`](Verilog.lean) to emit a module from an existing
`Netlist.Checked`. The result retains diagnostic origins on failure.
`Netlist.synthesizeFiles` handles analysis and formats those diagnostics for
the [Lean and CLI entry points](../../../ImplementationNotes.md#exporting-structural-verilog).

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
The extraction limits
above still apply, including the restrictions on state and composite assignments.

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
