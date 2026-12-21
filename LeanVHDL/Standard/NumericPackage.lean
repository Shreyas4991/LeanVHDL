/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.VHDL2008.IEEE.NumericBit
import LeanVHDL.Standard.VHDL2008.IEEE.NumericStd
import LeanVHDL.Standard.LogicOperations

/-!
# Linking the embedded IEEE.NUMERIC_STD and IEEE.NUMERIC_BIT packages

The interface supplies overloads, parameter names, constraints and defaults.
The checks here pair those declarations with their VHDL bodies and verify
the nominal types accepted by the Lean evaluator. STD_MATCH uses the
nine-by-nine table in the original package body.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Numeric

open VHDLFrontEnd Standard.IEEE

/-- Compare formal lists including defaults, while ignoring case and whitespace. -/
private def profile (tree : CST.Tree) : List String :=
  (tree.children.takeWhile fun
    | .token t => t.canonical != "is" && t.text != ";"
    | _ => true).flatMap fun child => child.tokens.map (·.canonical)

/-- Check each public completion once. Private arithmetic helpers have
no corresponding declaration in the package interface. -/
def checkBodies (spec body : CST.Tree) (name := "NUMERIC_STD") : Except String Nat := do
  let declarations := (spec.find .subprogramDecl).map profile
  let mut remaining := (body.find .subprogramBody).map profile
  for key in declarations do
    unless remaining.contains key do
      throw s!"missing {name} completion for {String.intercalate " " key}"
    remaining := remaining.erase key
  unless remaining.filterMap (·[1]?) == ["signed_num_bits", "unsigned_num_bits",
      "add_unsigned", "add_signed", "divmod", "xsll", "xsrl", "xsra", "xrol", "xror",
      "unsigned_equal", "signed_equal", "unsigned_less", "signed_less",
      "unsigned_less_or_equal", "signed_less_or_equal"] do
    throw s!"unexpected private {name} subprogram or duplicate completion"
  return declarations.length

/-- Extract MATCH_TABLE in the declaration order of STD_ULOGIC. -/
private def matchEntries (body : CST.Tree) : Except String (Array Bool) := do
  let [decl] := (body.find .constantDecl).filter fun t =>
      t.tokens[1]?.any (·.canonical == "match_table")
    | throw "missing NUMERIC_STD.MATCH_TABLE"
  let _ :: rows := decl.find .aggregate | throw "missing MATCH_TABLE aggregate"
  let rows := rows.map fun row => row.tokens.filterMap fun token =>
    match token.canonical with
    | "true" => some true
    | "false" => some false
    | _ => none
  unless rows.length == 9 && rows.all (·.length == 9) do throw "invalid MATCH_TABLE dimensions"
  return rows.flatten.toArray

run_cmd
  if let .error message := checkBodies numericStd numericStdBody then Lean.throwError message
  if let .error message := checkBodies numericBit numericBitBody "NUMERIC_BIT" then
    Lean.throwError message
  if let .error message := matchEntries numericStdBody then Lean.throwError message

/-- Shared positional table verified during the Lean build. -/
private def matchTable : Array Bool := (matchEntries numericStdBody).toOption.getD #[]

/-- Match logic levels with the STD_MATCH wildcard and weak-level rules. -/
def matchesLogic (a b : Logic) : Bool := matchTable[9 * a.index + b.index]!

/-- Select the vector operand, including integer-left and scalar-left overloads.
The result supplies the interpretation for conversions from two integers. -/
def domain (args : List TypeId) (result : TypeId) : TypeId :=
  (args.find? Builtin.numericVector).getD (args.head?.getD result)

/-- Identify the package for a diagnostic, including integer conversions
whose numeric vector only occurs in the result. -/
def packageName (input result : TypeId) : String :=
  if Builtin.bitNumeric input || Builtin.bitNumeric result then "NUMERIC_BIT" else "NUMERIC_STD"

/-- Concatenation remains an implicit array operation. STD_MATCH also
has overloads for STD_ULOGIC and STD_ULOGIC_VECTOR. -/
def handles (op : String) (input result : TypeId) : Bool :=
  op == "std_match" || (op != "&" && (Builtin.numericVector input || Builtin.numericVector result))

/-- Validate a numeric function against its original vector and element types.
The declaration supplies the NATURAL constraint on unsigned integer operands. -/
def signature (op : String) (args : List TypeId) (result : TypeId) : Bool := Id.run do
  let i := Builtin.integer
  let b := Builtin.boolean
  if op == "std_match" then
    return result == b && [Builtin.logic, Builtin.logicVector, Builtin.signed, Builtin.unsigned].any
      (fun t => args == [t, t])
  let v := (args.find? Builtin.numericVector).getD result
  unless Builtin.numericVector v do return false
  let twoState := Builtin.bitNumeric v
  let s := if twoState then Builtin.bit else Builtin.logic
  let signed := if twoState then Builtin.bitSigned else Builtin.signed
  let unsigned := if twoState then Builtin.bitUnsigned else Builtin.unsigned
  let pair := [[v,v], [v,i], [i,v]].contains args
  let scalar := [[s,v], [v,s]].contains args
  return match op with
  | "to_signed" | "to_unsigned" =>
    result == (if op == "to_signed" then signed else unsigned) &&
      [[i,i], [i,result]].contains args
  | "resize" => result == v && [[v,i], [v,v]].contains args
  | "to_integer" => args == [v] && result == i
  | "abs" => v == signed && args == [v] && result == v
  | "+" | "-" => result == v && (pair || scalar || (op == "-" && v == signed && args == [v]))
  | "*" | "/" | "mod" | "rem" | "minimum" | "maximum" => pair && result == v
  | "=" | "/=" | "<" | "<=" | ">" | ">=" => pair && result == b
  | "?=" | "?/=" | "?<" | "?<=" | "?>" | "?>=" => pair && result == s
  | "find_leftmost" | "find_rightmost" => args == [v,s] && result == i
  | "shift_left" | "shift_right" | "rotate_left" | "rotate_right"
  | "sll" | "srl" | "sla" | "sra" | "rol" | "ror" => args == [v,i] && result == v
  | "and" | "or" | "xor" | "nand" | "nor" | "xnor" =>
    ((scalar || args == [v,v]) && result == v) || (args == [v] && result == s)
  | "not" => args == [v] && result == v
  | "to_x01" | "to_x01z" | "to_ux01" => !twoState && args == [v] && result == v
  | "to_01" => !twoState && args == [v,s] && result == v
  | "is_x" => !twoState && args == [v] && result == b
  | "to_string" | "to_ostring" | "to_hstring" => args == [v] && result == Builtin.string
  | _ => false

end LeanVHDL.ResolvedCore.Semantic.Numeric
