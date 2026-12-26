<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Circuit interfaces and hardware models

[Hardware.compile](Hardware.lean) elaborates a design and chooses a circuit
representation. Both expose port metadata from the checked hierarchy.
Use `#eval_vhdl` or `leanvhdl eval` for one combinational sample and
`#synth_vhdl` or `leanvhdl synth` to emit Verilog.

| Representation | Signal model | Input histories | Export |
| --- | --- | --- | --- |
| [`Netlist.Machine`](Netlist/README.md) | Single-driver Boolean nets, latches and registers | `runBits` | Flat or hierarchical, optional optimization |
| [`Resolved.Machine`](Resolved/README.md) | IEEE logic, shared drivers, bidirectional pins and edge registers | `run` | Flat or hierarchical, driver-local optimization |

Both use the same [module linker](Netlist/Modules.lean) and
[schematic viewer](Netlist/Schematic/Build.lean). Open the
[two-transceiver example](../../LeanVHDLTest/Examples/LeanFiles/SharedBus/Pair.lean)
to inspect a hierarchy with a shared bus.

The [binary evaluator](Netlist/Evaluate.lean) and [resolved equations](Resolved/Semantics.lean)
have separate correctness results. The [pipeline](../../CompilationPipeline.md#resolved-signals-and-bidirectional-pins)
explains where resolution occurs across component boundaries.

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
