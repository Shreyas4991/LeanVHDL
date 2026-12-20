/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Source
import LeanVHDL.ResolvedCore.API
import LeanVHDL.ResolvedCore.Semantic

/-!
# VHDL analysis and elaboration

The resolved core connects parsed design files to checked hierarchies. It exposes a scalar
elaborator and a general semantic analyzer that handles source libraries, sequential
statements and concurrent designs.

`indexFiles` collects declarations without selecting a top.
`Semantic.Concurrent.elaborateFiles` builds the hierarchy used by circuit extraction. The
shorter `elaborateFiles` name selects the scalar path.
-/
