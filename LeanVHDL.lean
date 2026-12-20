/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd
import LeanVHDL.Standard
import LeanVHDL.ResolvedCore
import LeanVHDL.CircuitIR

/-!
# VHDL designs in Lean

LeanVHDL brings together the VHDL-2008 frontend, built-in packages, semantic analysis and
typed circuits. A design starts as a concrete syntax tree obtained from a file or a Lean
quotation.

`ResolvedCore.Semantic.Concurrent.elaborateFiles` selects a top and builds a checked
hierarchy. `CircuitIR.Netlist.generate` can then extract a circuit from designs in the
supported combinational subset.
-/
