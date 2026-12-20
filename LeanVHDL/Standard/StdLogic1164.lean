/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import Lean

/-!
# Nine-valued IEEE logic

`Logic` represents the nine values of `ieee.std_logic_1164` and implements scalar logical
operations, edge detection and driver resolution. Character conversions use the package's
enumeration order.

Resolution handles a single driver separately so that a lone `'-'` retains its value.
-/

namespace LeanVHDL.ResolvedCore

inductive Logic where
  | u | x | zero | one | z | w | low | high | dc
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Logic

def all : List Logic := [.u, .x, .zero, .one, .z, .w, .low, .high, .dc]

def toChar : Logic → Char
  | .u => 'U' | .x => 'X' | .zero => '0' | .one => '1' | .z => 'Z'
  | .w => 'W' | .low => 'L' | .high => 'H' | .dc => '-'

def ofChar? (ch : Char) : Option Logic := all.find? (fun value => value.toChar == ch)

def toX01 : Logic → Logic
  | .zero | .low => .zero
  | .one | .high => .one
  | _ => .x

def not : Logic → Logic
  | .u => .u | .zero | .low => .one | .one | .high => .zero | _ => .x

def and (a b : Logic) : Logic :=
  if a.toX01 == .zero || b.toX01 == .zero then .zero
  else if a == .u || b == .u then .u
  else if a.toX01 == .one && b.toX01 == .one then .one
  else .x

def or (a b : Logic) : Logic :=
  if a.toX01 == .one || b.toX01 == .one then .one
  else if a == .u || b == .u then .u
  else if a.toX01 == .zero && b.toX01 == .zero then .zero
  else .x

def xor (a b : Logic) : Logic :=
  if a == .u || b == .u then .u
  else if a.toX01 == .x || b.toX01 == .x then .x
  else if a.toX01 == b.toX01 then .zero else .one

def risingEdge (event : Bool) (previous current : Logic) : Bool :=
  event && previous.toX01 == .zero && current.toX01 == .one

def fallingEdge (event : Bool) (previous current : Logic) : Bool :=
  event && previous.toX01 == .one && current.toX01 == .zero

private def index : Logic → Nat
  | .u => 0 | .x => 1 | .zero => 2 | .one => 3 | .z => 4
  | .w => 5 | .low => 6 | .high => 7 | .dc => 8

private def resolutionRows : Array String := #[
  "UUUUUUUUU", "UXXXXXXXX", "UX0X0000X", "UXX11111X", "UX01ZWLHX",
  "UX01WWWWX", "UX01LWLWX", "UX01HWWHX", "UXXXXXXXX"]

def resolvePair (a b : Logic) : Logic :=
  (ofChar? ((resolutionRows[a.index]!).toList[b.index]!)).getD .x

def resolve : List Logic → Logic
  | [value] => value
  | values => values.foldl resolvePair .z

end Logic
end LeanVHDL.ResolvedCore
