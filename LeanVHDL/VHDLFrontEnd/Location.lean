/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import Lean

/-!
# Locations of embedded and included VHDL designs

The editor needs the position at which a design starts to interpret its VHDL
source spans. Named designs store this information alongside their declarations,
so importing a design preserves its location without changing the syntax tree.
-/

namespace LeanVHDL.VHDLFrontEnd

open Lean

/-- Location of a design relative to the module that defines it. -/
inductive DesignLocation where
  /-- Zero-based line and UTF-16 column of the first character in a Lean quotation. -/
  | embedded (line column : Nat)
  /-- File name as written in the include command, relative to the defining module. -/
  | included (path : String)
  deriving Inhabited, ToExpr

/-- Navigation metadata indexed by the fully qualified Lean declaration name. -/
initialize designLocations : MapDeclarationExtension DesignLocation ←
  mkMapDeclarationExtension

/-- Translate the raw parser's UTF-8 start offset into an editor position. -/
def DesignLocation.ofSyntax? (file : FileMap) (body : Syntax) : Option DesignLocation := do
  let pos := file.utf8PosToLspPos (← body.getPos?)
  return .embedded pos.line pos.character

end LeanVHDL.VHDLFrontEnd
