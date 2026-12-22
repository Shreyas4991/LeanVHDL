<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Circuit interfaces and Boolean netlists

The [netlist generator](Netlist/README.md) extracts logic, latches and registers from
an elaborated VHDL design. A program records which signal each gate drives,
which nets it reads and the order in which the gates can run. For combinational
designs, `#eval_vhdl` and `leanvhdl eval` evaluate this program on one input.

[`Netlist.Machine`](Netlist/Machine.lean) adds state to the same program.
Use `runBits` to apply successive samples. Both `#synth_vhdl` and
`leanvhdl synth` use this machine to emit flat or hierarchical Verilog.
The [optimizer](Netlist/Optimize.lean) preserves sampled circuit behavior.

## Identifying a signal

[Source.capture](Source.lean) gathers the declarations, generics, local
objects and ports of a particular instance. An object ID refers to that
elaborated design. Two instances can give their local signals the same
name without connecting them.

A port map can give one net several names. For example, a parent signal
`t.x` and a child output `t.u.o` can refer to the same net. The net keeps
both views and identifies the leaf that supplies the value. Selections
retain the original subtype and the ordinal path into the composite object.

## Wiring and evaluation

An [interface](Basic.lean) assigns each port a type and its source metadata.
A wire selects an input of the required type or supplies a constant.
[Connection lemmas](Connections.lean) describe how these selections compose.

[Routing](Netlist/Routing.lean) connects the ports to the slots used by
the [evaluator](Netlist/Evaluate.lean). A downstream project can use
`Netlist.Checked` to inspect the same program and its validation evidence.
CircleanN uses this interface to interpret the gates over real-valued time.

For VHDL waits, delays and delta cycles, use the
[simulator](../Simulation.lean).
