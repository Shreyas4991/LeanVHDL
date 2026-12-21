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

We’re working towards full VHDL-2008 support. You can already write and
simulate circuits ranging from a [half adder](LeanVHDLTest/Examples/LeanFiles/HalfAdder.lean)
to [two devices sharing a bus](LeanVHDLTest/Examples/LeanFiles/SharedBus/Bench.lean).

## Getting started

[Install Lean](https://lean-lang.org/install/) and the Lean 4 extension for
VS Code. Open the LeanVHDL folder in VS Code and run the following command
in the terminal.

```sh
lake build
```

Open [Clock.lean](LeanVHDLTest/Examples/LeanFiles/Clock.lean) and place your
cursor on the first `#trace_vhdl` command. You should see two signals in the
Infoview, `clk` and `mirror`.

## Simulate your first circuit

Here’s a shorter version of the same example. Copy it into a new Lean file
in the project to simulate the first 20 ns.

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

The clock changes every 5 ns. To measure its period, click the rising edge
at 5 ns and Shift-click the next one at 15 ns. The two cursors should be
**10 ns** apart.

At first glance, `clk` and `mirror` look identical. Select 5 ns and click
**Expand Δ**. You’ll see `clk` rise first and `mirror` follow one *delta
cycle* later. Both updates happen at 5 ns. A delta cycle lets the simulator
propagate a change through the circuit without advancing time.

Try changing `after 5 ns` to `after 2 ns` and measure the period again.

## Already have a VHDL file?

Use `#include_vhdl` to bring it into Lean. For example, put this in a Lean
file at the root of this repository to try the
[half adder](LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl).

```lean
import LeanVHDL

#include_vhdl "LeanVHDLTest/Examples/VHDLfiles/half_adder.vhdl" as dut

#eval_vhdl dut "11"
```

Here `"11"` sets both inputs to `1`. The result is `01` because the half
adder lists the sum first (`0`) and the carry second (`1`). Try `"10"` and
see what changes.

## More examples

- [Self-checking AND gate](LeanVHDLTest/Examples/LeanFiles/Verification/AndGate.lean) shows how to check a circuit’s output with `assert` and read reports below the waveform.
- [Four-bit ALU](LeanVHDLTest/Examples/LeanFiles/Sequential/ALU/Bench.lean) shows how to use a VHDL package defined in [another Lean file](LeanVHDLTest/Examples/LeanFiles/Sequential/ALU/Operations.lean).
- [Shared bus](LeanVHDLTest/Examples/LeanFiles/SharedBus/Export.lean) shows what happens when two devices drive different values. Expand the bus at 15 ns to find the two bits they disagree on.

You can find the rest of the [Lean examples](LeanVHDLTest/Examples/LeanFiles)
and [VHDL files](LeanVHDLTest/Examples/VHDLfiles) in the test library.

## Using LeanVHDL in your own project

If your project and LeanVHDL are in the same parent folder, add this to
your project’s `lakefile.toml`.

```toml
[[require]]
name = "LeanVHDL"
path = "../LeanVHDL"
```

Make sure both projects use the same [Lean version](lean-toolchain), then
run `lake update LeanVHDL` in your project. You can now `import LeanVHDL`
and try the clock example there.

## Further reading

See the [implementation notes](ImplementationNotes.md) for current limits,
waveform controls and terminal commands. If you’re curious about how the
simulator works, follow [a design from source to waveform](CompilationPipeline.md)
or read about [where LeanVHDL and GHDL differ](VHDL2008StandardVsGHDL.md).

## License

Extracted from CircleanN. LeanVHDL is licensed under [GPL-3.0-only](LICENSE).
See [source provenance and licenses](LeanVHDL/Standard/README.md#source-provenance-and-licenses)
for the bundled VHDL files.
