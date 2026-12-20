/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Basic

/-!
# Predefined type identifiers

The semantic analyzer uses these `TypeId` constants to refer to predefined VHDL types,
including the universal numeric types used for literals. Their indices correspond to the
initial type table built by `bootstrapStandard`.
-/

namespace LeanVHDL.ResolvedCore.Semantic

namespace Builtin
def boolean : TypeId := ⟨0⟩
def bit : TypeId := ⟨1⟩
def logic : TypeId := ⟨2⟩
def integer : TypeId := ⟨3⟩
def time : TypeId := ⟨4⟩
def logicVector : TypeId := ⟨5⟩
def character : TypeId := ⟨6⟩
def real : TypeId := ⟨7⟩
def string : TypeId := ⟨8⟩
def bitVector : TypeId := ⟨9⟩
def severity : TypeId := ⟨10⟩
def universalInteger : TypeId := ⟨11⟩
def universalReal : TypeId := ⟨12⟩
end Builtin

end LeanVHDL.ResolvedCore.Semantic
