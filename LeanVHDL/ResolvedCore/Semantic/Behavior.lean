/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Behavior.Analyze

/-!
# Sequential VHDL behavior

The behavior layer describes and checks the sequential code inside processes and
subprograms. Its typed bodies keep the control flow, signal transactions and suspension
points needed during concurrent analysis.
-/
