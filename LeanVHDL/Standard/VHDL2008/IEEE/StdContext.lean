/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.VHDLFrontEnd.Elab

/-!
# IEEE.IEEE_STD_CONTEXT

IEEE_STD_CONTEXT makes STD_LOGIC_1164 and NUMERIC_STD visible to a design
unit through a single context reference.

The embedded VHDL is distributed under Apache-2.0. See the adjacent LICENSE.
-/

namespace LeanVHDL.ResolvedCore.Standard.IEEE

open LeanVHDL.VHDLFrontEnd

/-- The VHDL-2008 context declaration for `IEEE.IEEE_STD_CONTEXT`. -/
def stdContext : CST.Tree :=
  [vhdl|context IEEE_STD_CONTEXT is
  library IEEE;
  use IEEE.STD_LOGIC_1164.all;
  use IEEE.NUMERIC_STD.all;
end context IEEE_STD_CONTEXT;
|]

end LeanVHDL.ResolvedCore.Standard.IEEE
