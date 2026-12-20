/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Basic

/-!
# Standard types and operators for the scalar core

The scalar elaborator uses these tables of predefined types, subtypes, packages and
overloaded operators. They also provide time-unit scales and executable definitions for
scalar operations.

The package table recognizes `ieee.numeric_std` imports. Its arithmetic exports are still
unavailable in the scalar core.
-/

namespace LeanVHDL.ResolvedCore

namespace Standard
def boolean : TypeId := ⟨0⟩
def bit : TypeId := ⟨1⟩
def logic : TypeId := ⟨2⟩
def integer : TypeId := ⟨3⟩
def time : TypeId := ⟨4⟩
def logicVector : TypeId := ⟨5⟩

def types : Array TypeDecl := #[
  ⟨"std.standard.boolean", .boolean⟩,
  ⟨"std.standard.bit", .bit⟩,
  ⟨"ieee.std_logic_1164.std_ulogic", .stdULogic⟩,
  ⟨"std.standard.integer", .integer⟩,
  ⟨"std.standard.time", .time⟩,
  ⟨"ieee.std_logic_1164.std_ulogic_vector", .array logic⟩]

private def signature (packageName name : String) (args : List TypeId)
    (result : TypeId) (builtin : Builtin) : Subprogram :=
  { packageName, name, parameters := args.map (fun type => { type }), result, builtin }

def subprograms : Array Subprogram := Id.run do
  let mut result := #[]
  for (type, pkg, ops) in [
      (logic, "ieee.std_logic_1164", [Builtin.logicNot, .logicAnd, .logicNand, .logicOr, .logicNor, .logicXor, .logicXnor]),
      (boolean, "std.standard", [Builtin.boolNot, .boolAnd, .boolNand, .boolOr, .boolNor, .boolXor, .boolXnor]),
      (bit, "std.standard", [Builtin.bitNot, .bitAnd, .bitNand, .bitOr, .bitNor, .bitXor, .bitXnor])] do
    for (name, op) in ["not", "and", "nand", "or", "nor", "xor", "xnor"].zip ops do
      result := result.push (signature pkg name (if name == "not" then [type] else [type, type]) type op)
  for type in [boolean, bit, logic, integer, time] do
    let pkg := if type == logic then "ieee.std_logic_1164" else "std.standard"
    result := result.push (signature pkg "=" [type, type] boolean .equal)
    result := result.push (signature pkg "/=" [type, type] boolean .notEqual)
  for type in [integer, time] do
    for (name, op) in [("<", Builtin.less), ("<=", .lessEqual), (">", .greater), (">=", .greaterEqual)] do
      result := result.push (signature "std.standard" name [type, type] boolean op)
    for (name, op) in [("+", Builtin.add), ("-", .subtract)] do
      result := result.push (signature "std.standard" name [type, type] type op)
    result := result.push (signature "std.standard" "-" [type] type .negate)
    result := result.push (signature "std.standard" "+" [type] type .identity)
  result := result.push (signature "std.standard" "*" [integer, integer] integer .multiply)
  result := result.push (signature "std.standard" "/" [integer, integer] integer .divide)
  result := result.push (signature "std.standard" "*" [time, integer] time .multiply)
  result := result.push (signature "std.standard" "*" [integer, time] time .multiply)
  result := result.push (signature "std.standard" "/" [time, integer] time .divide)
  for (name, op) in [("rising_edge", Builtin.risingEdge), ("falling_edge", .fallingEdge)] do
    result := result.push {
      packageName := "ieee.std_logic_1164", name := name,
      parameters := [{ type := logic, class_ := .signal }], result := boolean, builtin := op }
  result := result.push (signature "ieee.std_logic_1164" "resolved" [logicVector] logic .resolved)
  return result

def resolved : SubprogramId := ⟨subprograms.size - 1⟩

def subtypes : Array SubtypeDecl := #[
  { name := "boolean", base := boolean },
  { name := "bit", base := bit },
  { name := "std_ulogic", base := logic },
  { name := "std_logic", base := logic, resolution := some resolved },
  { name := "integer", base := integer },
  { name := "time", base := time },
  { name := "natural", base := integer, constraint := .scalarRange 0 2147483647 .to },
  { name := "positive", base := integer, constraint := .scalarRange 1 2147483647 .to }]

def packageFor (type : TypeId) : String :=
  if type == logic || type == logicVector then "ieee.std_logic_1164" else "std.standard"

def packages : Array PackageDecl := #[
  ⟨"std.standard", true⟩, ⟨"ieee.std_logic_1164", true⟩, ⟨"ieee.numeric_std", false⟩]

/-- Physical units normalize to exact integer femtoseconds. -/
def timeUnit? : String → Option Int
  | "fs" => some 1 | "ps" => some 1000 | "ns" => some 1000000
  | "us" => some 1000000000 | "ms" => some 1000000000000
  | "sec" => some 1000000000000000 | "min" => some 60000000000000000
  | "hr" => some 3600000000000000000 | _ => none

end Standard

def valueHasType (types : Array TypeDecl) (value : Value) (type : TypeId) : Bool :=
  match types[type.index]?, value with
  | some ⟨_, .boolean⟩, .boolean _ => true
  | some ⟨_, .bit⟩, .bit _ => true
  | some ⟨_, .stdULogic⟩, .logic _ => true
  | some ⟨_, .integer⟩, .integer _ => true
  | some ⟨_, .time⟩, .time _ => true
  | _, _ => false

def valueInSubtype (types : Array TypeDecl) (subtype : SubtypeDecl) (value : Value) : Bool :=
  valueHasType types value subtype.base && match subtype.constraint, value with
    | .unconstrained, _ => true
    | .scalarRange left right direction, .integer v
    | .scalarRange left right direction, .time v =>
      if direction == .to then left ≤ v && v ≤ right else right ≤ v && v ≤ left
    | _, _ => false

/-- Pure primitive evaluation. Edge functions require a signal history instead. -/
def evalBuiltin (op : Builtin) (args : List Value) : Option Value :=
  match op, args with
  | .logicNot, [.logic a] => some (.logic a.not)
  | .logicAnd, [.logic a, .logic b] => some (.logic (a.and b))
  | .logicNand, [.logic a, .logic b] => some (.logic (a.and b).not)
  | .logicOr, [.logic a, .logic b] => some (.logic (a.or b))
  | .logicNor, [.logic a, .logic b] => some (.logic (a.or b).not)
  | .logicXor, [.logic a, .logic b] => some (.logic (a.xor b))
  | .logicXnor, [.logic a, .logic b] => some (.logic (a.xor b).not)
  | .boolNot, [.boolean a] => some (.boolean (!a))
  | .boolAnd, [.boolean a, .boolean b] => some (.boolean (a && b))
  | .boolNand, [.boolean a, .boolean b] => some (.boolean (!(a && b)))
  | .boolOr, [.boolean a, .boolean b] => some (.boolean (a || b))
  | .boolNor, [.boolean a, .boolean b] => some (.boolean (!(a || b)))
  | .boolXor, [.boolean a, .boolean b] => some (.boolean (a != b))
  | .boolXnor, [.boolean a, .boolean b] => some (.boolean (a == b))
  | .bitNot, [.bit a] => some (.bit (!a))
  | .bitAnd, [.bit a, .bit b] => some (.bit (a && b))
  | .bitNand, [.bit a, .bit b] => some (.bit (!(a && b)))
  | .bitOr, [.bit a, .bit b] => some (.bit (a || b))
  | .bitNor, [.bit a, .bit b] => some (.bit (!(a || b)))
  | .bitXor, [.bit a, .bit b] => some (.bit (a != b))
  | .bitXnor, [.bit a, .bit b] => some (.bit (a == b))
  | .equal, [a, b] => some (.boolean (a == b))
  | .notEqual, [a, b] => some (.boolean (a != b))
  | .identity, [a] => some a
  | .negate, [.integer a] => some (.integer (-a))
  | .negate, [.time a] => some (.time (-a))
  | .add, [.integer a, .integer b] => some (.integer (a+b))
  | .subtract, [.integer a, .integer b] => some (.integer (a-b))
  | .multiply, [.integer a, .integer b] => some (.integer (a*b))
  | .divide, [.integer a, .integer b] => if b == 0 then none else some (.integer (a.tdiv b))
  | .add, [.time a, .time b] => some (.time (a+b))
  | .subtract, [.time a, .time b] => some (.time (a-b))
  | .multiply, [.time a, .integer b] | .multiply, [.integer b, .time a] => some (.time (a*b))
  | .divide, [.time a, .integer b] => if b == 0 then none else some (.time (a.tdiv b))
  | .less, [.integer a, .integer b] | .less, [.time a, .time b] => some (.boolean (a < b))
  | .lessEqual, [.integer a, .integer b] | .lessEqual, [.time a, .time b] => some (.boolean (a ≤ b))
  | .greater, [.integer a, .integer b] | .greater, [.time a, .time b] => some (.boolean (a > b))
  | .greaterEqual, [.integer a, .integer b] | .greaterEqual, [.time a, .time b] => some (.boolean (a ≥ b))
  | .resolved, [.array values] => do
    let values ← values.mapM fun | .logic value => some value | _ => none
    return .logic (Logic.resolve values)
  | _, _ => none

end LeanVHDL.ResolvedCore
