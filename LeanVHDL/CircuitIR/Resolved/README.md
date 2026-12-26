<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# Resolved circuits

A bus has several independent drivers. Each device contributes a level,
and every device connected through an `inout` reads the resolved level.
For example, one device driving `1010` and another driving `1100` both
read `1XX0`. Releasing the first device reveals `1100`. A register in
the first device can still hold its previous sample of `1XX0`.

## Running a transceiver

The [transceiver](../../../LeanVHDLTest/Examples/LeanFiles/SharedBus/Transceiver.lean)
drives the pins on rising edges and samples them on falling edges.
In a Lean file in this repository, try the following.

```lean
import LeanVHDLTest.Examples.LeanFiles.SharedBus.Transceiver

open LeanVHDL LeanVHDLTest.Examples

#synth_vhdl SharedBus.transceiver

#eval show IO Unit from do
  let m ← IO.ofExcept (CircuitIR.Resolved.compile
    [{name := "transceiver", tree := SharedBus.transceiver}] {entity := "transceiver"})
  IO.println (← IO.ofExcept (m.run ["011010ZZZZ", "111010ZZZZ", "1110101100", "0110101100"]))
```

| Clock | Enable | Payload | External drive | Pins | Sampled |
| --- | --- | --- | --- | --- | --- |
| 0 | 1 | 1010 | ZZZZ | ZZZZ | UUUU |
| 1 | 1 | 1010 | ZZZZ | 1010 | UUUU |
| 1 | 1 | 1010 | 1100 | 1XX0 | UUUU |
| 0 | 1 | 1010 | 1100 | 1XX0 | 1XX0 |

Inputs and outputs follow declaration order, then left-to-right element
order. Each `inout` appears once on each side. The input character `.`
omits the external source on that pin. The character `Z` supplies a
connected source driving high impedance. The distinction matters because
a single IEEE driver retains its value, even `-`, while resolving `-`
with `Z` yields `X`.

## What can be proved about the circuit

[Model.lean](Model.lean) gives each scalar net a finite index and an equation.
An equation reads an input, takes a single drive, resolves a list of drives,
or resolves a pad including its optional external drive. A register belongs
to a particular source on a particular net. Two processes driving one net
can therefore hold different values.

[Semantics.lean](Semantics.lean) defines `Satisfies` by simultaneous
equations. Supply an `Algebra V` for literals, logic, selection and resolution,
an `Environment n V` for boundary values, and a `State n V` for stored
contributions. The IEEE interpretation uses the same nine levels and tables
as simulation. A downstream interpretation can choose its own value type.
The resolver receives the complete ordered list of contributions.

| Result | Scope |
| --- | --- |
| [`Checked.satisfies_iff`](Schedule.lean) | A valuation satisfies every equation exactly when it is the result of the checked evaluator. |
| [`Checked.independent`](Schedule.lean) | Any two valid settling orders for the same graph yield the same valuation. The order of drivers within an equation stays fixed. |
| [`Machine.denotes_iff`](Denotation.lean) | Hiding internal nets and projecting the solved equations produces exactly the observed output bundle. |
| [`Machine.unique_output`](Denotation.lean) | Each checked machine has exactly one such bundle for fixed interpretation, environment and state. |
| [`Term.eval_simplify`](Optimize.lean) | Simplifying a driver expression preserves its IEEE value for every input valuation. |
| [`Register.hold` and `Register.capture`](Transition.lean) | A driver holds its own level between active edges and samples its input on an active edge. |
| [`Machine.transition_iff` and `Machine.unique_transition`](Transition.lean) | The sampled equations before and after a simultaneous update have exactly one successor, computed by `Machine.step`. |

The settling results apply to any interpretation. The transition results
use the IEEE interpretation and stable inputs. The first sample leaves
storage unchanged. These proofs do not establish physical timing, the
correctness of VHDL extraction or equivalence of the emitted Verilog.

## Viewing and exporting a shared bus

Open [Pair.lean](../../../LeanVHDLTest/Examples/LeanFiles/SharedBus/Pair.lean)
and select the first `#netlist_vhdl`. Each of the four `RESOLVE` nodes
combines one contribution from each device. Double-click `left_side` to
see its registers, then select **↑ Parent** to return. The second command
shows the same circuit on one sheet.

The [module plan](Plan.lean) uses the [common linker](../Netlist/Modules.lean).
A root bidirectional port stays an `inout wire`. Inside retained children,
`pins__drive` is the child's contribution and `pins__read` is what the
child sees after resolution. The caller owns any conversion in either
direction. This distinction also allows different port widths and bounds.

The two instances in the example share one module definition. To retain
just the right-hand instance, use the following in the same namespace.

```lean
#synth_vhdl pair (imports := [transceiver])
  (hierarchical := true) (flatten := ["left_side"]) (dontTouch := ["right_side"])
```

The [optimizer](Optimize.lean) folds literal operations and selectors with
constant tests or equal arms. It keeps all assignments, storage and driver
identities. It respects the same preservation attributes and paths as the
binary model. Even an unprotected `not (not x)` cannot generally become
`x` here. For example, a high-impedance input becomes unknown.

## Extraction and hardware limits

[Layout](Layout.lean), [process lowering](Processes.lean) and
[extraction](Extract.lean) accept IEEE logic scalars and vectors, direct
port maps, static selections, concatenation, simple logical operations,
complete conditionals testing equality with a literal and registers on
direct input clocks. [Port conversions](Conversions.lean) use the existing
pure-function lowering for wiring, permutations and supported bitwise
operations. Operations that require a Boolean comparison, a word operator
or a conditional formula in the converter are rejected. Custom resolution
functions, combinational cycles, latches and delayed assignments fall outside
this profile.

[Machine.step](Machine.lean) assumes stable data before each clock edge.
The first vector establishes clock levels. Later vectors settle with the
old register values, update all active registers from that observation,
then settle again. Use [simulation](../../Simulation.lean) for delta cycles,
physical delays and changes coincident with an edge.

[Verilog export](Verilog.lean) retains independent drives. A child output
used solely to drive a bus connects directly to that wire. Registered
releases use separate data and output enable registers. Use binary clocks
and controls. Verilog cannot preserve all nine IEEE levels. Keep weak levels,
initialization and contention checks in Lean or GHDL. See the
[comparison record](../../../tests/runs/resolved-hierarchy.json) and the
[initialization difference](../../../VHDL2008StandardVsGHDL.md#port-bounds-and-nested-generic-packages).
