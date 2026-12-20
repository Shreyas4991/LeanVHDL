/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

/-!
# Identifiers for built-in operations

`Builtin` names the operations that the scalar core can call directly. Its constructors
distinguish Boolean, bit and IEEE logic operations and identify arithmetic, comparisons,
edge detection and resolution in resolved subprogram signatures.
-/

namespace LeanVHDL.ResolvedCore

inductive Builtin where
  | logicNot | logicAnd | logicNand | logicOr | logicNor | logicXor | logicXnor
  | boolNot | boolAnd | boolNand | boolOr | boolNor | boolXor | boolXnor
  | bitNot | bitAnd | bitNand | bitOr | bitNor | bitXor | bitXnor
  | equal | notEqual | less | lessEqual | greater | greaterEqual
  | add | subtract | multiply | divide | negate | identity
  | risingEdge | fallingEdge | resolved
  deriving Repr, BEq, Inhabited

end LeanVHDL.ResolvedCore
