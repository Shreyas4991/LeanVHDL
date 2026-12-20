<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Resolved VHDL to `Circuit`

The returned `Netlist.Checked` contains the original checked design, every named
view of each net, source processes and assignments, a dependency-ordered gate
list, and checked connection/scheduling facts. Calling `checked.circuit policy`
builds an actual `Circuit Cell` using `wire`, `comp`, `tensor`, and `primitive`.
Each stage routes its inputs, runs the extracted gate beside the identity, and
updates its output wire. It does not wrap the entire design in an opaque primitive.

`policy gate pin` supplies an assumed delay window for the gate's input/output
pair. `gate.expression.info pin` and `gate.output` retain the original pin names,
modes, source object IDs, selection paths, subtypes and origins. `gate.info`
retains the original component identity and architecture. Repeated references
to a source pin remain connected to the same net; the sampled contract permits
independent samples at expression occurrences. Source `after` expressions,
evaluated femtosecond values, inertial/transport modes and rejection annotations
are retained in `gate.assignments`. They do not establish physical contracts.

## Supported extraction

* Strong two-state Boolean, bit and std_logic logic: constants, references,
  `not`, `and`, `nand`, `or`, `nor`, `xor`, `xnor`, equality and inequality.
* Single scalar signal assignments and total conditional assignment trees.
  Different branches become muxes; identical data branches retain their source
  timing alternatives. This covers the droop example's edge-dependent buffers.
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

* `Wiring.comp`, `Wiring.apply_comp`, `Wiring.connected`, and the denotation lemmas
  in `Connections.lean` expose routing without inspecting circuit constructors.
* `Gate.circuit_iff` exposes a generated stage's primitive contract and frame
  condition: every other wire keeps its entire history.
* `run_iff`, `Execution.preserves`, and `Execution.contracts` connect serial arrow
  composition with consistent per-net histories.
* `Checked.trace` turns an execution of the generated circuit into named-net
  histories satisfying every extracted gate and both top-level interfaces.
* `Checked.connected` proves that each original port-map connection has a shared
  net. `Connected.symm`, `trans`, `net_eq`, `read_eq`, and `histories` support
  reasoning through connection chains and aliases.
* `Checked.receptive` proves feasibility for every input history under the
  generated sampled contracts.
* `Checked.zero_denote_iff` identifies the generated circuit's zero-delay
  denotation with `Program.eval`, connecting executable logic checks to the
  arrow semantics.

`Program.named?` finds a net through any preserved hierarchical spelling.
CircleanN extends this API with path and pulse certificates.

## Validation and scope

Use `compilePaths` to read VHDL files in analysis order and `Program.evalBits` to
apply a binary vector. For example, from the project root run

```sh
lake exe leanvhdl eval half_adder 11 LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl
lake exe netlist_tests
```

The tests exercise generated arrow syntax, hierarchy, aliases, arrays,
generic constants, muxes, file input, bit ordering and rejection cases.
[Optional comparisons](../../../LeanVHDLTest/Differential/README.md) check the same evaluator
against settled GHDL outputs.
