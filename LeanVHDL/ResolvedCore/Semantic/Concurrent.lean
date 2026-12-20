/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.API

/-!
# Concurrent VHDL designs

The concurrent layer turns typed source regions into a hierarchy of instances, objects,
connected ports, processes and drivers. It handles binding and configuration choices as well
as generic specialization.

`analyzeFiles` produces a reusable program. `elaborateProgram` builds and validates the
hierarchy for a chosen top and set of generic values.
-/
