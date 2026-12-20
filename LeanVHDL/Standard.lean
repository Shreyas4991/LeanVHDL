/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.Standard.Sources
import LeanVHDL.Standard.StdLogic1164
import LeanVHDL.Standard.Scalar
import LeanVHDL.Standard.Declarations
import LeanVHDL.Standard.Bootstrap
import LeanVHDL.Standard.Operations

/-!
# Standard VHDL packages and sources

The standard library supplies the declarations, types and executable operations that
LeanVHDL provides for `STD` and `IEEE` packages. Both the scalar elaborator and the general
analyzer use these definitions. The separate `ResolvedCore.Standard.sources` catalog
provides the VHDL-2008 syntax trees elaborated from the quoted package sources.

The declarations live in the `LeanVHDL.ResolvedCore` namespaces so that package operations
and user code share the same representations of types and values.
-/
