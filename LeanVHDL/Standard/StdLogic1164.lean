/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.Standard.LogicTables

/-!
# Nine-valued IEEE logic

`Logic` represents the nine values of `ieee.std_logic_1164` and implements scalar logical
operations, edge detection and driver resolution. Character conversions use the package's
enumeration order.

Resolution handles a single driver separately so that a lone `'-'` retains its value.
-/

namespace LeanVHDL.ResolvedCore

/-- Enumeration values in the order specified by STD_ULOGIC. -/
inductive Logic where
  | u | x | zero | one | z | w | low | high | dc
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Logic

open Standard.IEEE

/-- All nine states in declaration order. -/
def all : List Logic := [.u, .x, .zero, .one, .z, .w, .low, .high, .dc]

/-- Position in STD_ULOGIC and its table dimensions. -/
def index : Logic → Nat
  | .u => 0 | .x => 1 | .zero => 2 | .one => 3 | .z => 4
  | .w => 5 | .low => 6 | .high => 7 | .dc => 8

/-- VHDL character literal without quotes. -/
def toChar (value : Logic) : Char := alphabet[value.index]!

/-- Decode one case-sensitive STD_ULOGIC character. -/
def ofChar? (ch : Char) : Option Logic := (alphabet.idxOf? ch).bind (all[·]?)

/-- Evaluate a two-dimensional array indexed by two STD_ULOGIC values. -/
private def lookup (table : BinaryTable) (a b : Logic) : Logic :=
  all[table[9 * a.index + b.index]!]!

/-- Map a weak bit to its strong level and all other non-binary states to X. -/
def toX01 (a : Logic) : Logic := all[tables.x01[a.index]!]!

/-- Remove drive strength while retaining high impedance. -/
def toX01Z (a : Logic) : Logic := all[tables.x01z[a.index]!]!

/-- Remove drive strength while retaining the uninitialized state. -/
def toUX01 (a : Logic) : Logic := all[tables.ux01[a.index]!]!

/-- Negation uses the package's NOT_TABLE. -/
def not (a : Logic) : Logic := all[tables.negation[a.index]!]!

/-- Conjunction with the controlling zero and unknown states from AND_TABLE. -/
def and : Logic → Logic → Logic := lookup tables.conjunction

/-- Disjunction with the controlling one and unknown states from OR_TABLE. -/
def or : Logic → Logic → Logic := lookup tables.disjunction

/-- Exclusive disjunction from XOR_TABLE. -/
def xor : Logic → Logic → Logic := lookup tables.exclusive

/-- Compare the current and previous levels with the checked event predicate. -/
private def matchesEdge (edge : Edge) (event : Bool) (previous current : Logic) : Bool :=
  event && previous.toX01.index == edge.previous && current.toX01.index == edge.current

/-- A scalar operation ready to apply across a vector. -/
structure Operator where
  /-- Combine two elements or update the reduction accumulator. -/
  combine : Logic → Logic → Logic
  /-- Starting value for a reduction, including a null vector. -/
  initial : Logic
  /-- Negate the result once for NAND, NOR and XNOR. -/
  finish : Logic → Logic

/-- Select the positive table and final operation once per vector. -/
def operator? (name : String) : Option Operator := do
  let op ← tables.operators.lookup name
  return {
    combine := lookup op.table
    initial := ← all[op.initial]?
    finish := if op.complement then Logic.not else id }

/-- A rising edge requires an event from a low level to a high level. -/
def risingEdge (event : Bool) (previous current : Logic) : Bool :=
  matchesEdge tables.rising event previous current

/-- A falling edge requires an event from a high level to a low level. -/
def fallingEdge (event : Bool) (previous current : Logic) : Bool :=
  matchesEdge tables.falling event previous current

/-- Combine two drivers using the resolution table from the VHDL body. -/
def resolvePair : Logic → Logic → Logic := lookup tables.resolution

/-- RESOLVED preserves a single driver verbatim, including a lone dash. -/
def resolve : List Logic → Logic
  | [value] => value
  | values => values.foldl resolvePair all[tables.initial]!

end Logic
end LeanVHDL.ResolvedCore
