/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.CircuitIR.Netlist.Evaluate

/-!
# Combinational netlist extraction

The netlist library translates a supported VHDL hierarchy into an ordered Boolean program
and a typed circuit. The program can evaluate concrete inputs, while the circuit supports
reasoning about signal histories under a chosen delay policy.

`compileFiles` starts with source files. `generate` accepts a hierarchy that has already
passed concurrent elaboration. `compilePaths` reads designs from disk and `Program.evalBits`
evaluates binary vectors in port order.
-/
