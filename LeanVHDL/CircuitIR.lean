/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

/-
This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.CircuitIR.Basic
import LeanVHDL.CircuitIR.Semantics
import LeanVHDL.CircuitIR.Source
import LeanVHDL.CircuitIR.Connections
import LeanVHDL.CircuitIR.Netlist

/-!
# Typed circuits and their timing semantics

The circuit library represents hardware as compositions of typed components and wires. It
provides a relational interpretation over signal histories and an extractor for
combinational VHDL designs.

`Circuit` is the structural representation. `Circuit.denote` gives a circuit its behavior
under a chosen model of the primitives. `Netlist.generate` connects this representation to
checked VHDL hierarchies.
-/
