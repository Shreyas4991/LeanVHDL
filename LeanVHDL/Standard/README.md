<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-->

# VHDL standard library

Import `LeanVHDL` to use the standard environment.
The declaration namespaces stay under `LeanVHDL.ResolvedCore` so that
clients use the same type IDs, values and operators as the analyzer.

| Module | Responsibility |
| --- | --- |
| [Sources](Sources.lean) | Parsed STD and IEEE quotations with logical libraries and original file names |
| [LogicTables](LogicTables.lean) | Body profile checks, lookup tables, reductions and edge predicates from the IEEE quotation |
| [LogicOperations](LogicOperations.lean) | Scalar and vector operations, conversions and formatting |
| [NumericPackage](NumericPackage.lean) | Public NUMERIC_STD and NUMERIC_BIT profiles, linked completions and the STD_MATCH table |
| [NumericStd](NumericStd.lean) | Signed and unsigned arithmetic, comparisons, shifts, conversions and resizing |
| [Fixed](Fixed/Operations.lean) | IEEE fixed-point instances, exponent ranges, exact arithmetic, rounding, saturation and text conversions |
| [MathReal](MathReal.lean) | Real elementary functions and domain diagnostics for both IEEE math packages |
| [Floating](Floating/Operations.lean) | FLOAT_GENERIC_PKG instances, binary formats, special values, rounding and conversions |
| [Binary64](Binary64.lean) | Precision, rounding and range checks for scalar floating-point values |
| [Decimal](Decimal.lean) | Decimal formatting shared by TEXTIO and numeric diagnostics |
| [TextFields](TextFields.lean) | TEXTIO field parsing, formatting and failure handling during initialization and simulation |
| [StdLogic1164](StdLogic1164.lean) | Nine-valued logic, edge detection and resolution |
| [Builtins](Builtins.lean) and [Scalar](Scalar.lean) | Primitive identifiers, scalar types, subtype bounds, exact time units, overloaded signatures and evaluation |
| [Types](Types.lean) and [Declarations](Declarations.lean) | Semantic type IDs, package scopes, declarations and operator profiles |
| [Bootstrap](Bootstrap.lean) | Initial type and subtype tables, bindings, resolution functions and physical units |
| [Operations](Operations.lean) | Predefined operations, vector logic, arithmetic, signature checks and native service identification |

The timed simulator implements both overloads of `std.env.stop` and `std.env.finish`
[in Lean](../../ImplementationNotes.md#explicit-termination).
The [embedded ENV source](VHDL2008/STD/Env.lean#L48) declares
`RESOLUTION_LIMIT` with result subtype `DELAY_LENGTH`. The
[built-in interface](Declarations.lean#L36) makes it available during
analysis. The [evaluator](Operations.lean#L200) returns one femtosecond
during elaboration and simulation.

The [numeric example](../../LeanVHDLTest/Examples/LeanFiles/Arithmetic/MultiplyAccumulate.lean)
uses `ieee.numeric_std` to accumulate signed products.

## Quoted VHDL-2008 designs

The [STD](VHDL2008/STD) and [IEEE](VHDL2008/IEEE) modules contain 5 and 24
design files respectively. Each package declaration and body lives in its own
`[vhdl| … |]` quotation in the same Lean module. Contexts and package
instantiations are quoted in the same way.

Lean checks the quotations during elaboration. The resulting `CST.Tree` values
are available individually or as a list of `SourceFile` values with logical
libraries and original file names. Neither files nor a VHDL parser are needed
to load the compiled trees.

```lean
import LeanVHDL.Standard.Sources

open LeanVHDL.ResolvedCore

#check Standard.STD.textIOBody
#check Standard.IEEE.numericStd
#check Standard.IEEE.numericStdBody
#guard Standard.sources.length == 29
```

For example, [NumericStd.lean](VHDL2008/IEEE/NumericStd.lean) contains both
the IEEE declaration and its body. `Standard.IEEE.numericStdBody.source`
recovers the body text, comments and all. Large quotations use a
[compact syntax tree](../VHDLFrontEnd/Packed.lean) to stay within Lean’s
recursion limit. The elaborator checks that decoding preserves the entire
parser result. `lake test` independently reparses each compiled tree’s source
and compares the complete trees, including token positions.

## Indexing the quoted STANDARD package

Use `ResolvedCore.indexStandardFiles` to inspect declarations in the embedded
library. Supply the quoted STANDARD tree in the logical library STD together
with any units that use it. The input order and file names do not affect
which package supplies the implicit declarations.

```lean
import LeanVHDL

open LeanVHDL.ResolvedCore

vhdl sink where
  entity sink is
    port (x : in bit);
  end entity;
end vhdl

def sinkIndex : Result Units.Index :=
  indexStandardFiles [
    {name := "sink", tree := sink},
    {name := "standard", library := "std", tree := Standard.STD.standard}]

def typedSink : Result Semantic.Library := do
  Semantic.analyzeIndex (← sinkIndex)
```

This index contains a single source declaration for STD.STANDARD. At the port,
`BIT` and `STD.STANDARD.BIT` resolve to the same declaration. All package
interfaces in this mode come from the supplied source units. Missing packages
must be supplied explicitly.

`Semantic.analyzeIndex` binds the predefined types to the declarations in
the quotation. `Semantic.Concurrent.elaborateIndex` carries that choice
through elaboration. The [clock test](../../LeanVHDLTest/Standard/Bootstrap.lean)
runs the resulting design with `Simulation.run` and checks both clock edges
and the delta cycles of the second signal.

For ordinary designs `indexFiles` adds the same quotation automatically.
It appends the package after the user's files so diagnostics retain their
source numbers. The snapshot omits the scalar BIT and BOOLEAN rising and
falling edge overloads. Lean adds those four signatures in the STANDARD
scope. `NOW` reads the physical time of the current simulation cycle.

A design mentioning TEXTIO also loads its complete [interface](VHDL2008/STD/TextIO.lean).
The [accumulator](../../LeanVHDLTest/Examples/LeanFiles/Verification/TextIO.lean)
reads one input record per nanosecond and writes its running total.
[Native procedures](../Simulation/TextIO/Compile.lean) implement the stream
operations in Lean. See the [usage notes](../../ImplementationNotes.md#textio-streams)
for the supported types and limits.

When a design mentions `STD_LOGIC_1164`, the index also includes TEXTIO and
both [IEEE quotations](VHDL2008/IEEE/StdLogic1164.lean). The analyzer uses
the public declarations for overload selection and subtype resolution.
[The package compiler](../../CompilationPipeline.md#bind-ieee-logic-to-the-quoted-package)
checks profiles and extracts executable tables from the body. Specialized
Lean routines supply vector loops, conversions, signal history and I/O.
[The logic suite](../../LeanVHDLTest/Standard/Logic.lean) checks every ordered
pair of logic states against independent expectations.

Mentioning `NUMERIC_STD` adds the numeric declaration and body after those
dependencies. [The numeric suite](../../LeanVHDLTest/Standard/Numeric.lean)
checks all 256 pairs of four-bit vectors in both signed and unsigned
arithmetic. See [the numeric execution notes](../../ImplementationNotes.md#signed-and-unsigned-arithmetic)
for result widths and diagnostic behavior.

[The two-valued suite](../../LeanVHDLTest/Standard/NumericFamilies.lean)
repeats the operand sweep with `NUMERIC_BIT`. The two `_UNSIGNED`
packages run their quoted VHDL bodies on plain vectors. Their calls
delegate to `NUMERIC_BIT` or `NUMERIC_STD`. The
[bit accumulator](../../LeanVHDLTest/Examples/LeanFiles/Arithmetic/BitAccumulator.lean)
imports the IEEE bit context and displays a carry in the waveform.

`indexStandardFiles Standard.sources` indexes all 29 embedded units. The index
includes 14 package declarations, 11 bodies, two package instances and two
contexts. The two overloads of `STD.TEXTIO.BREAD` have distinct declaration IDs.
`FIXED_PKG`, `FLOAT_PKG` and the formal package of `FLOAT_GENERIC_PKG` retain
their generic maps and template links. Designs using `FIXED_PKG` or
instantiating `FIXED_GENERIC_PKG` execute [fixed-point arithmetic](../../ImplementationNotes.md#fixed-point-arithmetic)
with the settings of that instance. The [gain stage](../../LeanVHDLTest/Examples/LeanFiles/Arithmetic/FixedGain.lean)
shows both overflow policies on the same product.

[The regression suite](../../LeanVHDLTest/Standard/Index.lean) checks the entire
catalog in reverse order. A separate test checks calls to `BREAD` and `BWRITE`
against the full package, including INPUT and OUTPUT. Foreign attributes in
ENV and TEXTIO remain source text and never invoke an external simulator.

`FLOAT_PKG` specializes `FLOAT_GENERIC_PKG` with the embedded `FIXED_PKG`.
[The precision example](../../LeanVHDLTest/Examples/LeanFiles/Arithmetic/FloatingPrecision.lean)
shows the difference between binary32 and binary64 addition. See
[floating-point arithmetic](../../ImplementationNotes.md#floating-point-arithmetic)
for bit positions, conversions and supported ranges.

The [real](VHDL2008/IEEE/MathReal.lean) and
[complex](VHDL2008/IEEE/MathComplex.lean) packages expose their quoted
interfaces. UNIFORM and all complex operations execute the embedded VHDL
bodies. The pure real functions share a [Lean evaluator](MathReal.lean).
See the [math pipeline](../../CompilationPipeline.md#evaluate-real-and-complex-math)
for the precision boundary and declaration checks.

## Source provenance and licenses

The quoted designs come from the installed VHDL-2008 source tree of GHDL 6.0.0
(`6.0.0.r0.ge589c698c`, LLVM, arm64 macOS). The Lean modules preserve the
decoded VHDL text. The original `standard.vhdl`, `numeric_bit.vhdl` and
`numeric_std.vhdl` used Latin-1 and were converted to UTF-8 for inclusion in Lean.

- [ENV](VHDL2008/STD/Env.lean) and [TEXTIO](VHDL2008/STD/TextIO.lean) retain
  Tristan Gingold’s copyright notices and GPL-2.0-or-later terms. LeanVHDL
  distributes them under the [GPL version 3](../../LICENSE) option.
- [STANDARD](VHDL2008/STD/Standard.lean) contains the declaration generated by
  [GHDL’s installation rules](https://github.com/ghdl/ghdl/blob/v6.0.0/Makefile.in#L143-L145).
  It records the target’s predefined types and ranges. It has no separate
  source header. The snapshot matches `ghdl --disp-standard --std=08` on that build.
- The [IEEE sources](VHDL2008/IEEE) retain their original notices and
  [Apache License 2.0](VHDL2008/IEEE/LICENSE). The two context files and
  the empty STD_LOGIC_TEXTIO package have no individual VHDL headers.

When refreshing a quotation, preserve its original notices and the IEEE
license. Changes to the set of packages also require updating [the catalog](Sources.lean)
and the [source tests](../../LeanVHDLTest/Standard/Sources.lean).
