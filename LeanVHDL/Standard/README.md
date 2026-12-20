<!--
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only
-->

# VHDL standard library

Import `LeanVHDL.Standard` for the built-in environment implemented by
LeanVHDL. The declaration namespaces stay under `LeanVHDL.ResolvedCore` so that
clients use the same type IDs, values and operators as the analyzer.

| Module | Responsibility |
| --- | --- |
| [StdLogic1164](StdLogic1164.lean) | Nine-valued logic, edge detection and resolution |
| [Builtins](Builtins.lean) and [Scalar](Scalar.lean) | Primitive identifiers, scalar types, subtype bounds, exact time units, overloaded signatures and evaluation |
| [Types](Types.lean) and [Declarations](Declarations.lean) | Semantic type IDs, package scopes, declarations and operator profiles |
| [Bootstrap](Bootstrap.lean) | Initial type and subtype tables, bindings, resolution functions and physical units |
| [Operations](Operations.lean) | Predefined operations, vector logic, arithmetic, signature checks and STD.ENV procedure recognition |

The general analyzer uses the same environment for every design. It recognizes
the existing `std.env.stop` and `std.env.finish` signatures. `ieee.numeric_std`
remains an interface-only package. The port covers the existing subset of
VHDL-2008.

Run `lake exe resolved_core_tests` and `lake exe semantic_tests` from the
LeanVHDL root. With GHDL installed, `python3 LeanVHDL/ResolvedCore/Tests/GhdlScalar.py`
compares the scalar truth tables and resolution behavior against GHDL.
