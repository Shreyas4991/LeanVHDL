/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.CST
import LeanVHDL.VHDLFrontEnd.Lexer
import LeanVHDL.VHDLFrontEnd.Parser
import LeanVHDL.VHDLFrontEnd.Syntax
import LeanVHDL.VHDLFrontEnd.Elab
import LeanVHDL.VHDLFrontEnd.Unexpanders

/-!
# Reading and writing VHDL in Lean

The frontend turns VHDL source into concrete syntax trees and displays those trees as Lean
quotations. It includes the lexer, the parser for whole files and fragments, and the Lean
syntax and elaborators for embedding VHDL.
-/
