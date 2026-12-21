<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# LeanVHDL

Write VHDL-2008 inside Lean, simulate a testbench, and inspect its signals
in the Lean Infoview with ProofWidgets. You can also load existing VHDL
files and run tests from the terminal. The standard library sources are
bundled with LeanVHDL. Building, simulating and testing require no GHDL installation.

LeanVHDL supports a growing subset of VHDL-2008, including combinational
circuits, clocked processes, hierarchical designs, shared `std_logic` buses,
transport and inertial delays, signal attributes and postponed processes.
Testbenches can use persistent process variables, `case` statements,
procedures, nonrecursive pure functions, `assert` and `report`.
Use `std.env.stop` or `std.env.finish` to end a run and inspect the
final waveform and optional integer status in Lean.
See the [implementation notes](ImplementationNotes.md#timed-simulation)
for current limits.

## Set up

[Install Lean](https://lean-lang.org/install/) and open the repository root
in VS Code with the Lean 4 extension. In the integrated terminal, run

```sh
lake build
```

The project pins its Lean version in [lean-toolchain](lean-toolchain).
To see a waveform immediately, open
[Clock.lean](LeanVHDLTest/Examples/LeanFiles/Clock.lean) and place the
cursor on the first `#trace_vhdl` command.

### Use LeanVHDL in another Lean project

Add the following to a sibling project's `lakefile.toml` and run `lake update LeanVHDL`.

```toml
[[require]]
name = "LeanVHDL"
path = "../LeanVHDL"
```

Use the same Lean toolchain in both projects. You can now put either
example below in its own Lean file.

## Evaluate a circuit

```lean
import LeanVHDL

open LeanVHDL

set_option linter.style.emptyLine false in
vhdl source where
  entity inverter is
    port (
      x : in bit;
      y : out bit
    );
  end entity;

  architecture rtl of inverter is
  begin
    y <= not x;
  end architecture;
end vhdl

#eval_vhdl source "1"  -- prints 0
```

The inverter maps input `1` to output `0`. Try the
[half adder](LeanVHDLTest/Examples/LeanFiles/HalfAdder.lean) for a circuit
with multiple inputs and outputs.

## Simulate a clock

```lean
import LeanVHDL

set_option linter.style.emptyLine false in
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal clk, mirror : bit := '0';
  begin
    clk <= not clk after 5 ns;
    mirror <= clk;
  end architecture;
end vhdl

#trace_vhdl source (until := 20 ns)
```

Place the cursor on `#trace_vhdl`. Click the rising edge at 5 ns and
Shift-click the next one at 15 ns to measure the **10 ns period**.
Choose **Expand Δ** at 5 ns to see `mirror` follow `clk` one update later at the
same physical time. In a terminal, Lean displays the waveform as a table.

## Use an existing VHDL file

In a Lean file at the repository root, include the
[half adder](LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl) and evaluate it.

```lean
import LeanVHDL

#include_vhdl "LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl" as dut

#eval_vhdl dut "11"
```

The same combinational example runs from the terminal.

```sh
lake exe leanvhdl eval half_adder 11 LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl
```

Both print `01`. The sum is low and the carry is high.

## Explore the examples

Browse the [Lean examples](LeanVHDLTest/Examples/LeanFiles) and
[VHDL files](LeanVHDLTest/Examples/VHDLfiles) in the test library.

| Example | What to look for |
| --- | --- |
| [Self-checking AND gate](LeanVHDLTest/Examples/LeanFiles/Verification/AndGate.lean) | Check the output at 5 ns and 10 ns and read the reports below the waveform. |
| [Clocked testbench](LeanVHDLTest/Examples/LeanFiles/Verification/Finish.lean) | Finish after checking three rising edges of a free-running clock. |
| [Response timeout](LeanVHDLTest/Examples/LeanFiles/Verification/Stop.lean) | Stop inside a procedure at 3 ns and inspect the returned status. |
| [Early sampling](LeanVHDLTest/Examples/LeanFiles/Verification/Sampling.lean) | Click the warning time to inspect the failed assertion, then advance one delta to see the corrected value. |
| [Delta chain](LeanVHDLTest/Examples/LeanFiles/DeltaChain.lean) | Follow a change through three signals without advancing physical time. |
| [Register](LeanVHDLTest/Examples/LeanFiles/Register.lean) | See which input values the register captures on rising clock edges. |
| [Counter](LeanVHDLTest/Examples/LeanFiles/Sequential/Counter.lean) | Watch a procedure increment a process variable and the count wrap at 35 ns. |
| [Request controller](LeanVHDLTest/Examples/LeanFiles/Sequential/Controller.lean) | Follow the state transitions in a function and measure the acknowledgement pulse. |
| [Four-bit ALU](LeanVHDLTest/Examples/LeanFiles/Sequential/ALU/Bench.lean) | Try addition, XOR, AND and inversion from an [imported VHDL package](LeanVHDLTest/Examples/LeanFiles/Sequential/ALU/Operations.lean). |
| [Hierarchy](LeanVHDLTest/Examples/LeanFiles/Hierarchy.lean) | Open **Signals** to compare two instances of one entity. |
| [Contention](LeanVHDLTest/Examples/LeanFiles/Contention.lean) and [handoff](LeanVHDLTest/Examples/LeanFiles/Handoff.lean) | Compare conflicting drivers with a transfer that keeps the wire low. |
| [Shared bus](LeanVHDLTest/Examples/LeanFiles/SharedBus/Bench.lean) | Instantiate an [imported transceiver](LeanVHDLTest/Examples/LeanFiles/SharedBus/Transceiver.lean) twice and inspect the bus at 20 ns. |
| [Delay](LeanVHDLTest/Examples/LeanFiles/Delay/Inertial.lean) | Compare which pulses survive transport and inertial delay. |
| [Signal attributes](LeanVHDLTest/Examples/LeanFiles/Scheduling/Attributes.lean) | Watch `'stable` and `'quiet` respond to a repeated write. |
| [Postponed processes](LeanVHDLTest/Examples/LeanFiles/Scheduling/Postponed.lean) | Compare two observers sampling before and after the circuit settles. |

## Further reading

- [Implementation notes](ImplementationNotes.md) cover the Lean API, simulator and waveform controls.
- [Building and testing](ImplementationNotes.md#building-and-testing) explains how to run the regression suites, check one design and compare results with GHDL.
- [VHDL-2008 and GHDL](VHDL2008StandardVsGHDL.md) records the differences we found and the behavior LeanVHDL implements.

## License

Extracted from CircleanN. LeanVHDL is licensed under [GPL-3.0-only](LICENSE).
See [source provenance and licenses](LeanVHDL/Standard/README.md#source-provenance-and-licenses)
for the bundled VHDL files.
