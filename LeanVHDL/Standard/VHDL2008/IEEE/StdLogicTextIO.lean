/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.VHDLFrontEnd.Elab

/-!
# IEEE.STD_LOGIC_TEXTIO

STD_LOGIC_TEXTIO preserves the package name for older designs. Its VHDL-2008
declaration is empty because STD_LOGIC_1164 supplies the text I/O overloads.

The embedded VHDL is distributed under Apache-2.0. See the adjacent LICENSE.
-/

namespace LeanVHDL.ResolvedCore.Standard.IEEE

open LeanVHDL.VHDLFrontEnd

/-- The VHDL-2008 package declaration for `IEEE.STD_LOGIC_TEXTIO`. -/
def stdLogicTextIO : CST.Tree :=
  [vhdl|package std_logic_textio is
  -- empty.
end std_logic_textio;
|]

end LeanVHDL.ResolvedCore.Standard.IEEE
