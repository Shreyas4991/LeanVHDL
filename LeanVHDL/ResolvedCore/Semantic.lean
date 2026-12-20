/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Analyze
import LeanVHDL.ResolvedCore.Semantic.Behavior
import LeanVHDL.ResolvedCore.Semantic.Concurrent

/-!
# General VHDL semantic analysis

The general analyzer checks declarations and expressions, then sequential bodies, then
concurrent regions. Each stage exposes its own representation and validation routines.

`Semantic.analyzeFiles` produces a source library. `Behavior.analyzeFiles` adds typed
process and subprogram bodies. `Concurrent.elaborateFiles` specializes the design for a
selected top.
-/
