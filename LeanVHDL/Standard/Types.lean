/-
Copyright (c) 2026 CircleanN Authors.
Authors: CircleanN Authors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Basic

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
