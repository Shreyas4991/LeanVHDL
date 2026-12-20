<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only
-->

# Optional GHDL comparisons

These developer tools compare LeanVHDL results with a separate VHDL-2008
implementation. They require Python 3 and GHDL on the search path. The default
build and `lake test` run independently of this directory.

Run the commands below from the project root. Each script can run separately
after the build. Temporary work libraries stay outside the source tree.

```sh
lake build
python3 tools/ghdl/GhdlScalar.py
python3 tools/ghdl/GhdlSemantic.py
python3 tools/ghdl/GhdlBehavior.py
python3 tools/ghdl/GhdlConcurrent.py
python3 tools/ghdl/GhdlNetlist.py
```

| Script | Compared results |
| --- | --- |
| [Scalar](GhdlScalar.py) | IEEE 1164 truth tables and resolution |
| [Semantic](GhdlSemantic.py) | Acceptance of declaration fixtures |
| [Behavior](GhdlBehavior.py) | Acceptance of sequential behavior fixtures |
| [Concurrent](GhdlConcurrent.py) | Acceptance, instance counts and visible process counts |
| [Netlist](GhdlNetlist.py) | Settled output vectors from `leanvhdl eval` and a VHDL testbench |

The netlist suite checks all 38 binary input cases across 15 designs. It samples
each GHDL output after a settling interval. It does not check transient timing.

## Concurrent comparison rules

The concurrent suite checks the language rules independently where GHDL 6.0.0
has the following known limitations.

- No parser support for explicit `inertial` port actuals (6.5.7.3).
- Acceptance of out-of-range generate configurations (3.4.2).
- Acceptance of a null waveform in a concurrent assignment (11.6).
- Missing multiple-source errors for undriven or unbound output ports connected
  to one unresolved actual (6.4.2.3).
- An LLVM linker failure for a direct instance naming a later architecture in
  the same source file after its entity has been analyzed (11.7.1).

These exceptions are narrow and inspect the observed result. Unrelated GHDL
failures remain failures. The tree printer's null-generate placeholder is not
counted as an elaborated block (14.5.3), and implicit input-expression processes
are excluded from visible-process comparisons. Native tests check those implicit
processes explicitly.

The rule references are to [IEEE Std 1076-2008](https://faculty-web.msoe.edu/johnsontimoj/Common/FILES/VHDL_2008.pdf),
particularly 3.4, 6.5.7, 7.3, 10.2, 11.2–11.8 and 14.3–14.5.
GHDL itself documents [partial VHDL-2008 support](https://ghdl.github.io/ghdl/using/ImplementationOfVHDL.html).
Passing these fixtures is evidence for their covered cases, not a language-wide
conformance certificate.
