/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.Time
import LeanVHDL.VHDLFrontEnd
import LeanVHDL.Standard
import LeanVHDL.ResolvedCore
import LeanVHDL.CircuitIR
import LeanVHDL.Evaluate
import LeanVHDL.Simulation
import LeanVHDL.Widgets.Waveform

/-!
# VHDL designs in Lean

LeanVHDL brings together the VHDL-2008 frontend, built-in packages, semantic
analysis, scalar simulation and typed circuits. Designs can come from a Lean
quotation or a VHDL file.

Use `#eval_vhdl` for combinational evaluation and `#trace_vhdl` to inspect
signal changes over time in the Infoview. The corresponding Lean functions
are `LeanVHDL.evaluate` and `LeanVHDL.trace`.

`ResolvedCore.Semantic.Concurrent.elaborateFiles` builds a checked hierarchy.
`Simulation.run` simulates that hierarchy. `CircuitIR.Netlist.generate` extracts
a circuit from designs in the supported combinational subset.
-/
