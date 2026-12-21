/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.VHDL2008.IEEE.StdLogic1164

/-!
# Compiling the lookup tables in IEEE.STD_LOGIC_1164

The quoted package body contains two-dimensional truth tables, unary tables
and strength conversions. This module checks their dimensions and translates
the character literals to enumeration positions once. Both the simulator
and the scalar evaluator use the resulting tables.

The package has a dedicated implementation for vector loops and stream
operations. Check each public body against its declaration before using it.
The comparison includes formal names, classes, modes, defaults and results.
-/

namespace LeanVHDL.ResolvedCore.Standard.IEEE

open VHDLFrontEnd

/-- One entry for each ordered pair of STD_ULOGIC values, in row-major order. -/
abbrev BinaryTable := Array Nat

/-- A binary operator and its corresponding reduction. Negation applies
to the final result, never to intermediate steps in a reduction. -/
structure LogicalOperator where
  /-- Positive operation used to combine two logic values. -/
  table : BinaryTable
  /-- Starting value specified by the reduction's local variable. -/
  initial : Nat
  /-- Whether the return expression applies NOT_TABLE. -/
  complement : Bool
  deriving Inhabited

/-- Required values after strength conversion at a clock event. -/
structure Edge where
  /-- Level from the signal's LAST_VALUE. -/
  previous : Nat
  /-- Level at the current event. -/
  current : Nat
  deriving Inhabited

/-- Tables and scalar constants used by the package's element-wise operations. -/
structure LogicTables where
  /-- All public subprograms with matching bodies. -/
  profiles : Nat
  /-- Operator symbols without quotes, paired with their implementations. -/
  operators : List (String × LogicalOperator)
  /-- Clock levels tested in RISING_EDGE. -/
  rising : Edge
  /-- Clock levels tested in FALLING_EDGE. -/
  falling : Edge
  /-- Resolution of two simultaneous drivers. -/
  resolution : BinaryTable
  /-- Initial value of the accumulator in RESOLVED. -/
  initial : Nat
  /-- Scalar conjunction. -/
  conjunction : BinaryTable
  /-- Scalar disjunction. -/
  disjunction : BinaryTable
  /-- Scalar exclusive disjunction. -/
  exclusive : BinaryTable
  /-- Scalar negation, also used after a reduction. -/
  negation : Array Nat
  /-- Strength removal, mapping unknown and high impedance to X. -/
  x01 : Array Nat
  /-- Strength removal preserving high impedance. -/
  x01z : Array Nat
  /-- Strength removal preserving uninitialized values. -/
  ux01 : Array Nat
  deriving Inhabited

/-- Character literals in declaration order. The integer representation
is shared by the logic type, vector elements and the table indices. -/
def alphabet : List Char := "UX01ZWLH-".toList

/-- Read the character inside a quoted logic literal. -/
private def position (token : CST.Token) : Except String Nat := do
  let some ch := token.text.toList[1]? | throw "expected a character literal"
  let some index := alphabet.idxOf? ch | throw s!"invalid STD_ULOGIC literal {token.text}"
  return index

/-- Ignore layout and case in identifiers while retaining token boundaries. -/
private def profile (tree : CST.Tree) : List String :=
  (tree.children.takeWhile fun
    | .token t => t.canonical != "is" && t.text != ";"
    | _ => true).flatMap fun child => child.tokens.map (·.canonical)

/-- Check the public completions and the three private TEXTIO helpers. -/
private def checkProfiles (spec body : CST.Tree) : Except String Nat := do
  let declarations := spec.find .subprogramDecl
  let mut remaining := body.find .subprogramBody
  for declaration in declarations do
    let key := profile declaration
    let [implementation] := remaining.filter (fun t => profile t == key)
      | throw s!"missing or duplicate IEEE body for {String.intercalate " " key}"
    if (implementation.find .sequentialStatements).isEmpty then
      throw "empty IEEE subprogram body"
    remaining := remaining.erase implementation
  unless remaining.map (fun t => (profile t)[1]?) ==
      [some "skip_whitespace", some "char2tribits", some "char2quadbits"] do
    throw "unexpected private STD_LOGIC_1164 subprograms"
  return declarations.length

/-- Check each row separately before flattening the positional aggregate. -/
private def table (constants : List CST.Tree) (name : String) (binary := false) :
    Except String (Array Nat) := do
  let [decl] := constants.filter (fun t => t.tokens[1]?.any (·.canonical == name))
    | throw s!"expected one IEEE constant {name}"
  let groups := decl.find .aggregate
  let expected := if binary then 10 else 1
  unless groups.length == expected && groups.all (fun t =>
      (t.children.filter (·.kind?.isSome)).length == 9) do
    throw s!"invalid dimensions for {name}"
  let literals := decl.tokens.filter (·.kind == .character)
  unless literals.length == (if binary then 81 else 9) do
    throw s!"invalid entries in {name}"
  return (← literals.mapM position).toArray

/-- Extract the initial value of a scalar fold over a logic vector. -/
private def initial (implementation : CST.Tree) : Except String Nat := do
  let [accumulator] := implementation.find .variableDecl | throw "expected a single accumulator"
  let [seed] := accumulator.tokens.filter (·.kind == .character)
    | throw "missing initial logic value"
  position seed

/-- Read the outer and nested applications in expression order. -/
private def applications (tree : CST.Tree) : List String :=
  (tree.find .appliedName).filterMap fun t => t.tokens.head?.map (·.canonical)

/-- A reduction uses the same lookup as the scalar overload, with an
optional NOT_TABLE applied after traversing the vector in reverse. -/
private def compileOperator (functions : List CST.Tree) (lookup : List (String × BinaryTable))
    (name : String) : Except String (String × LogicalOperator) := do
  let overloads := functions.filter (fun t => (profile t)[1]? == some ("\"" ++ name ++ "\""))
  let [scalar] := overloads.filter (fun t => (profile t).getLast? == some "ux01")
    | throw s!"missing scalar {name}"
  let [reduction] := overloads.filter (fun t => (profile t).getLast? == some "std_ulogic")
    | throw s!"missing reduction {name}"
  let [range] := reduction.find .attributeName | throw s!"missing range for {name}"
  unless range.tokens.getLast?.any (·.canonical == "reverse_range") do
    throw s!"unexpected iteration order for {name}"
  let [assignment] := reduction.find .variableAssignment | throw s!"invalid {name} fold"
  let [op, "l"] := applications assignment | throw s!"invalid {name} lookup"
  let some values := lookup.lookup op | throw s!"unknown logic table {op}"
  let [result] := reduction.find .returnStmt | throw s!"missing {name} return"
  let complement ← match applications scalar, applications result with
    | [key], [] => do
      unless key == op do throw s!"mismatched {name} tables"
      pure false
    | ["not_table", key], ["not_table"] => do
      unless key == op do throw s!"mismatched {name} tables"
      pure true
    | _, _ => throw s!"inconsistent scalar and reduction expressions for {name}"
  return (name, { table := values, initial := ← initial reduction, complement })

/-- Compile the event predicate using the order of the signal and
LAST_VALUE comparisons in the package's return expression. -/
private def compileEdge (functions : List CST.Tree) (name : String) : Except String Edge := do
  let [implementation] := functions.filter (fun t => (profile t)[1]? == some name)
    | throw s!"missing {name}"
  let [result] := implementation.find .returnStmt | throw s!"missing {name} return"
  let attributes := (result.find .attributeName).filterMap fun t => t.tokens.getLast?.map (·.canonical)
  unless attributes == ["event", "last_value"] && applications result == ["to_x01", "to_x01"] do
    throw s!"unexpected signal history in {name}"
  let [current, previous] := result.tokens.filter (·.kind == .character)
    | throw s!"missing {name} levels"
  return { previous := ← position previous, current := ← position current }

/-- Compile positional constants, scalar lookups, reductions and clock tests. -/
def compileTables (spec body : CST.Tree) : Except String LogicTables := do
  let [enumeration] := spec.find .enumerationType | throw "missing STD_ULOGIC"
  let literals := enumeration.tokens.filter (·.kind == .character)
  unless (← literals.mapM position) == List.range 9 do throw "unexpected STD_ULOGIC order"
  let profiles ← checkProfiles spec body
  let constants := body.find .constantDecl
  let functions := body.find .subprogramBody
  let [resolver] := functions.filter (fun t => (profile t)[1]? == some "resolved")
    | throw "expected a single RESOLVED implementation"
  unless applications resolver == ["s", "resolution_table", "s"] do
    throw "unexpected RESOLVED implementation"
  let conjunction ← table constants "and_table" true
  let disjunction ← table constants "or_table" true
  let exclusive ← table constants "xor_table" true
  let lookup := [("and_table", conjunction), ("or_table", disjunction), ("xor_table", exclusive)]
  let operators ← ["and", "nand", "or", "nor", "xor", "xnor"].mapM (compileOperator functions lookup)
  return {
    profiles, operators, conjunction, disjunction, exclusive
    rising := ← compileEdge functions "rising_edge"
    falling := ← compileEdge functions "falling_edge"
    initial := ← initial resolver
    resolution := ← table constants "resolution_table" true
    negation := ← table constants "not_table"
    x01 := ← table constants "cvt_to_x01"
    x01z := ← table constants "cvt_to_x01z"
    ux01 := ← table constants "cvt_to_ux01" }

-- Reject incompatible quotation changes when building LeanVHDL.
run_cmd
  if let .error message := compileTables stdLogic1164 stdLogic1164Body then
    Lean.throwError message

/-- Shared compiled representation of the checked-in IEEE package body. -/
def tables : LogicTables :=
  (compileTables stdLogic1164 stdLogic1164Body).toOption.getD default

end LeanVHDL.ResolvedCore.Standard.IEEE
