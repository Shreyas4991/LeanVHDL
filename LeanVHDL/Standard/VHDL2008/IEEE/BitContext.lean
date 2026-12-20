/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.VHDLFrontEnd.Elab

/-!
# IEEE.IEEE_BIT_CONTEXT

IEEE_BIT_CONTEXT makes NUMERIC_BIT operations visible to a design unit
through a single context reference.

The embedded VHDL is distributed under Apache-2.0. See the adjacent LICENSE.
-/

namespace LeanVHDL.ResolvedCore.Standard.IEEE

open LeanVHDL.VHDLFrontEnd

/-- The VHDL-2008 context declaration for `IEEE.IEEE_BIT_CONTEXT`. -/
def bitContext : CST.Tree :=
  [vhdl|context IEEE_BIT_CONTEXT is
  library IEEE;
  use IEEE.NUMERIC_BIT.all;
end context IEEE_BIT_CONTEXT;
|]

end LeanVHDL.ResolvedCore.Standard.IEEE
