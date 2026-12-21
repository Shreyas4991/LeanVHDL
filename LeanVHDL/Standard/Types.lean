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

/-- Nominal type of `BOOLEAN`. -/
def boolean : TypeId := ⟨0⟩

/-- Nominal type of `BIT`. -/
def bit : TypeId := ⟨1⟩

/-- Nominal type of `STD_ULOGIC`. -/
def logic : TypeId := ⟨2⟩

/-- Nominal type of `INTEGER`. -/
def integer : TypeId := ⟨3⟩

/-- Nominal type of `TIME`. -/
def time : TypeId := ⟨4⟩

/-- Nominal type of `STD_ULOGIC_VECTOR`. -/
def logicVector : TypeId := ⟨5⟩

/-- Nominal type of `CHARACTER`. -/
def character : TypeId := ⟨6⟩

/-- Nominal type of `REAL`. -/
def real : TypeId := ⟨7⟩

/-- Nominal type of `STRING`. -/
def string : TypeId := ⟨8⟩

/-- Nominal type of `BIT_VECTOR`. -/
def bitVector : TypeId := ⟨9⟩

/-- Nominal type of `SEVERITY_LEVEL`. -/
def severity : TypeId := ⟨10⟩

/-- Nominal type of `UNIVERSAL_INTEGER`. -/
def universalInteger : TypeId := ⟨11⟩

/-- Nominal type of `UNIVERSAL_REAL`. -/
def universalReal : TypeId := ⟨12⟩

/-- The nominal UNRESOLVED_UNSIGNED array type of IEEE.NUMERIC_STD. -/
def unsigned : TypeId := ⟨13⟩

/-- The nominal UNRESOLVED_SIGNED array type of IEEE.NUMERIC_STD. -/
def signed : TypeId := ⟨14⟩

/-- The nominal UNSIGNED array type of IEEE.NUMERIC_BIT. -/
def bitUnsigned : TypeId := ⟨15⟩

/-- The nominal SIGNED array type of IEEE.NUMERIC_BIT. -/
def bitSigned : TypeId := ⟨16⟩

/-- Numeric vectors whose elements are two-valued STANDARD.BIT. -/
def bitNumeric (type : TypeId) : Bool := type == bitUnsigned || type == bitSigned

/-- Signed and unsigned vectors from either numeric package. -/
def numericVector (type : TypeId) : Bool := type == unsigned || type == signed || bitNumeric type

/-- One-dimensional vectors with nine-valued STD_ULOGIC elements. -/
def logicArray (type : TypeId) : Bool := type == logicVector || type == unsigned || type == signed

/-- A packed vector for waveform display and VCD emission. -/
def packedVector (type : TypeId) : Bool := type == bitVector || bitNumeric type || logicArray type

end Builtin

end LeanVHDL.ResolvedCore.Semantic
