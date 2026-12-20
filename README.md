<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only
-->

# LeanVHDL

LeanVHDL embeds a subset of VHDL-2008 in Lean.
The [frontend](LeanVHDL/VHDLFrontEnd) parses source text and supports VHDL quotations.
The [resolved IR](LeanVHDL/ResolvedCore/README.md) represents declarations, typed
expressions, sequential behavior and [elaborated hierarchies](LeanVHDL/ResolvedCore/Semantic/Concurrent/README.md).
The [simulator](LeanVHDL/Simulation.lean) runs timed and clocked designs and
displays signal changes in the Lean Infoview using ProofWidgets.

The [standard library](LeanVHDL/Standard/README.md) includes the VHDL-2008
[STD](LeanVHDL/Standard/VHDL2008/STD) and [IEEE](LeanVHDL/Standard/VHDL2008/IEEE)
sources as Lean quotations, together with Lean implementations of the supported
operations. The [circuit IR](LeanVHDL/CircuitIR/README.md)
and [netlist generator](LeanVHDL/CircuitIR/Netlist/README.md) convert supported
designs to typed circuits. The circuit semantics use Mathlib for dense time.
Import `LeanVHDL.Standard.Sources` to access the quoted designs directly.

## Using the library

Add the following to a sibling project's `lakefile.toml` and run `lake update LeanVHDL`.

```toml
[[require]]
name = "LeanVHDL"
path = "../LeanVHDL"
```

```lean
import LeanVHDL

open LeanVHDL

set_option linter.style.emptyLine false in
vhdl source where
  entity inverter is
    port (x : in bit; y : out bit);
  end entity;

  architecture rtl of inverter is
  begin
    y <= not x;
  end architecture;
end vhdl

#eval_vhdl source "1"  -- prints 0
```

For programmatic use, `LeanVHDL.evaluate source "1"` returns an
`Except String String`. See the [embedded half adder](LeanVHDLTest/Examples/LeanFiles/HalfAdder.lean)
for a design with multiple inputs and outputs.

### Inspecting waveforms in the Infoview

Open [Clock.lean](LeanVHDLTest/Examples/LeanFiles/Clock.lean) and place the
cursor on either command to inspect a 10 ns clock and its zero-delay copy.

```lean
#trace_vhdl source (until := 1 us)
#trace_vhdl source (until := 5 ns) (deltas := true) (unit := ps)
```

The first command records 1 µs and opens a window on the first few clock
periods. The second shows individual updates at the first edge. At 5 ns the
clock rises in Δ0 and its copy follows in Δ1. The time bound includes every
update at that instant.

| To inspect | Use |
| --- | --- |
| Clock period | Click the first rising edge at 5 ns, then Shift-click the next at 15 ns. The A and B cursors measure 10 ns. |
| One update | Select A or B and use the single arrows to step. The value column follows both cursors. |
| Propagation at one time | Select the 5 ns cursor and choose **Expand Δ**. Step from Δ0 to Δ1 to see the copy change. |
| Longer runs | Use **+**, **−** and **Fit** to zoom. Pan with the slider or double arrows. |
| Instances | Open **Signals** to filter by path and toggle individual signals or a whole instance. Use **Arrange** to move or hide rows. |
| Declarations | Click a linked signal name to reveal the original identifier in Lean or an included VHDL file. |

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

`LeanVHDL.trace source` returns an `Except String LeanVHDL.Simulation.Trace`.
Use `result.history "clk"` for initial values and changes with exact times and
delta indices. The convenience method `result.samples "c"` applies only to
zero-time traces. For an elaborated design, `Simulation.start` and
`Simulation.step` expose each update individually.

### Working with physical time in Lean

[TimeUnit and Duration](LeanVHDL/Time.lean) are available through `import LeanVHDL`.
The eight standard units are `fs`, `ps`, `ns`, `us`, `ms`, `sec`, `min` and `hr`.
Conversions use exact rational numbers. Simulation durations are nonnegative
whole femtoseconds. For example, in the clock example's namespace you can write

```lean
open LeanVHDL

#eval TimeUnit.convert 1 .ns .ps             -- 1000
#eval (Duration.of 5 .ns).format .us         -- "0.005 us"
#eval Duration.ofRat? (1 / 10) .fs           -- none

def clockTrace := LeanVHDL.trace source (limits := .untilTime (.of 100 .ns))
```

Use `result.elapsed.inUnit .ns` for the trace duration and
`event.time.inUnit .ps` for an event timestamp. The trace's `completion`
distinguishes quiescence from reaching the inclusive time limit.

### Clocked designs and shared signals

Open a Lean example and put the cursor on its `#trace_vhdl` command.

| Example | What to inspect |
| --- | --- |
| [Register](LeanVHDLTest/Examples/LeanFiles/Register.lean) | The two-bit output samples data on rising edges at 5 and 15 ns. Expand either time to see the output update one delta later. |
| [Contention](LeanVHDLTest/Examples/LeanFiles/Contention.lean) | Two drivers disagree at 4 ns. The wire reads `X` until one releases it at 6 ns. Both release it by 8 ns. |
| [Handoff](LeanVHDLTest/Examples/LeanFiles/Handoff.lean) | At 2 ns the drivers exchange roles. The wire stays low, so only `'active` is true. |
| [SharedBus](LeanVHDLTest/Examples/LeanFiles/SharedBus/Bench.lean) | Two instances of an [imported transceiver](LeanVHDLTest/Examples/LeanFiles/SharedBus/Transceiver.lean) drive a four-bit bus on rising edges and sample it on falling edges. Both read `1XX0` at 20 ns. |

To use a device defined in another Lean module, import that module and pass
its VHDL quotation in `imports`. Dependencies are analyzed in list order in
the VHDL library `work`. Top inference considers the final quotation only.
In the shared bus example, the interactive command and the headless call use
the same designs.

```lean
#trace_vhdl bench (imports := [transceiver]) (until := 40 ns)

def busTrace := LeanVHDL.trace bench (imports := [transceiver])
  (limits := .untilTime (.of 40 .ns))
```

The simulator supports scalar signals, constrained bit and logic vectors,
static element and slice selections, direct ports including `inout`, delayed
assignments, loops and nonrecursive procedures. IEEE `std_logic` and
`std_logic_vector` resolve competing drivers per element. A driver can put
`Z` on a line to release it. Unresolved signals reject multiple sources.

Use `rising_edge` and `falling_edge` with bit, boolean or IEEE logic clocks.
A conditional wait listens to the signals in its condition unless it has an
explicit `on` list. A failed condition leaves the original timeout in place.
Signal history includes `'event`, `'active`, `'last_value`, `'last_event`,
`'last_active` and the current process's `'driving_value`.

Process variables, dynamic signal selections, user-defined resolution functions,
implicit signals such as `'stable` and `'quiet`, and postponed processes remain
unsupported in simulation.

Default safety bounds are 1,000 deltas per physical time, 10,000 total updates
and 10,000 instructions per process activation. Exceeding a safety bound reports
an error. Configure them with `maxDeltas`, `maxSteps` and `maxStatements`.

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

## Running a VHDL file

LeanVHDL builds, evaluates designs and runs its regression suite without GHDL.
Try the [half adder](LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl) with both inputs high.

```sh
lake build
lake exe leanvhdl eval half_adder 11 LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl
```

The result is `01` because the sum is low and the carry is high.
Use `leanvhdl eval TOP BITS FILE [FILE ...]` with the files in analysis order.
The command loads them into WORK, elaborates the top and prints the settled
outputs in flattened port order. Each input bit must be `0` or `1`. Pass
`''` for a design without inputs.

This command supports the [combinational subset](LeanVHDL/CircuitIR/Netlist/README.md).
It does not schedule events, execute clocked testbenches or produce waveforms.
Errors go to standard error and return a nonzero exit status.

## Building and testing

```sh
lake build
lake test
```

[Native CI](.github/workflows/ci.yml) runs both commands on pushes and pull
requests using the version in [lean-toolchain](lean-toolchain). It caches
Lake build artifacts and uses the committed [dependency manifest](lake-manifest.json).

`lake test` runs the native suites, including the simulator, embedded examples
and file inclusion tests. It also parses, reconstructs and indexes every bundled
library source, including on cached builds. The
[LeanVHDLTest](LeanVHDLTest.lean) library exposes `LeanVHDLTest.run` for Lean
callers. The following suites also have standalone drivers.

```sh
lake exe frontend_tests
lake exe resolved_core_tests
lake exe semantic_tests
lake exe behavior_tests
lake exe concurrent_tests
lake exe netlist_tests
```

To check an additional source tree, run `lake test -- --stdlib PATH`, where
`PATH` contains both `std/v08` and `ieee2008`. The original `--stdlib` flag
without a path runs the default suite.

Run the [optional GHDL comparisons](LeanVHDLTest/Differential/README.md) with
`lake exe ghdl_tests`. The five suites are written in Lean and require GHDL
only when invoked. Use `lake exe ghdl_tests behavior` to run a single suite.
To run all five suites on GitHub, select **Actions → GHDL comparisons → Run workflow**.
This [manual workflow](.github/workflows/ghdl.yml) installs GHDL 6.0.0 separately.

Extracted from CircleanN. LeanVHDL is licensed under [GPL-3.0-only](LICENSE).
See [source provenance and licenses](LeanVHDL/Standard/README.md#source-provenance-and-licenses)
for the bundled VHDL files.
