/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Parser.Basic

/-!
# Names, expressions and subtype indications

Names and expressions recur through association lists, ranges and qualified
expressions. External names also contain subtype indications. The parser keeps
these rules together and leaves the interpretation of applied names to analysis.
-/

namespace LeanVHDL.VHDLFrontEnd.Grammar

open CST

/-- Parse a nonempty association list with the element grammar for its context. -/
def associationList (element : P Unit) : P Unit := node .associationList do
  expect "("
  if ← isAt ")" then fail "an association list must not be empty"
  element
  while ← accept "," do element
  expect ")"

mutual

/-- Build nested names as selectors, applications and attributes extend a prefix. -/
partial def name : P Unit := node .name do
  let start := (← get).output.size
  if ← accept "<<" then externalName
  else if (← current).kind == .string || (← current).kind == .character then take
  else identifier
  repeat
    if ← accept "." then
      if !(← accept "all") then
        if (← current).kind == .string || (← current).kind == .character then take
        else identifier
      wrap start .selectedName
    else if ← isAt "(" then
      associations
      wrap start .appliedName
    else if ← isAt "[" then
      -- A following apostrophe makes the signature part of the prefix.
      -- Otherwise leave it for the alias or entity specification.
      let saved ← get
      signature
      unless ← isAt "'" do
        set saved
        break
    else if (← isAt "'") && (← look 1) != "(" then
      take
      if (← current).kind == .keyword then take else identifier
      if ← isAt "(" then associations
      wrap start .attributeName
    else break

/-- Read the object class, pathname and subtype after the opening `<<`. -/
private partial def externalName : P Unit := node .externalName do
  unless ["signal", "constant", "variable"].contains (← current).canonical do
    fail "expected an external object class"
  take
  if ← accept "@" then
    identifier
    expect "."
    identifier
    expect "."
    identifier
    while ← accept "." do identifier
  else
    if !(← accept ".") then
      while ← accept "^" do expect "."
    repeat
      identifier
      if ← accept "(" then
        expression
        expect ")"
        expect "."
      else if !(← accept ".") then break
  expect ":"
  subtype
  expect ">>"

/-- Parse the parameter and result marks that disambiguate an overloaded alias. -/
partial def signature : P Unit := node .signature do
  expect "["
  if !(← isAt "return") && !(← isAt "]") then
    name
    while ← accept "," do name
  if ← accept "return" then name
  expect "]"

/-- Read a nonempty association list. Port actuals may include INERTIAL. -/
partial def associations (portActual : Bool := false) : P Unit :=
  associationList (association portActual)

/-- Parse a positional actual or choices followed by an explicit association. -/
private partial def association (portActual : Bool := false) : P Unit := node .association do
  if portActual then discard (accept "inertial")
  discreteOrChoice
  while ← accept "|" do discreteOrChoice
  if ← accept "=>" then
    if !(← accept "open") then
      if portActual then discard (accept "inertial")
      expression

/-- Read a choice, an expression or a discrete range with its direction or constraint. -/
partial def discreteOrChoice : P Unit := do
  if (← isAt "others") || (← isAt "open") then node .choice take
  else
    let start := (← get).output.size
    expression
    if (← isAt "to") || (← isAt "downto") then
      take
      expression
      wrap start .range
    else if ← accept "range" then
      if !(← accept "<>") then discreteOrChoice
      wrap start .range

/-- Parse an expression, including the condition operator at the outermost level. -/
partial def expression : P Unit := node .expression do
  if ← isAt "??" then node .unaryExpr do take; primary
  else logicalExpression

/-- Group a chain of the same logical operator. NAND and NOR allow only two operands. -/
private partial def logicalExpression : P Unit := do
  let start := (← get).output.size
  relation
  let op := (← current).canonical
  if ["and", "or", "xor", "xnor", "nand", "nor"].contains op then
    take; relation; wrap start .binaryExpr
    if op != "nand" && op != "nor" then
      while ← isAt op do take; relation; wrap start .binaryExpr

/-- Parse a comparison, including the matching relational operators. -/
private partial def relation : P Unit := do
  let start := (← get).output.size
  shiftExpression
  if ["=", "/=", "<", "<=", ">", ">=", "?=", "?/=", "?<", "?<=", "?>", "?>="].contains
      (← current).canonical then
    take; shiftExpression; wrap start .binaryExpr

/-- Parse a single shift or rotation between simple expressions. -/
private partial def shiftExpression : P Unit := do
  let start := (← get).output.size
  simpleExpression
  if ["sll", "srl", "sla", "sra", "rol", "ror"].contains (← current).canonical then
    take; simpleExpression; wrap start .binaryExpr

/-- Group an optional sign followed by addition, subtraction and concatenation. -/
private partial def simpleExpression : P Unit := do
  let start := (← get).output.size
  if (← isAt "+") || (← isAt "-") then
    take; term; wrap start .unaryExpr
  else term
  while ["+", "-", "&"].contains (← current).canonical do
    take; term; wrap start .binaryExpr

/-- Group multiplication, division, MOD and REM from left to right. -/
private partial def term : P Unit := do
  let start := (← get).output.size
  factor
  while ["*", "/", "mod", "rem"].contains (← current).canonical do
    take; factor; wrap start .binaryExpr

/-- VHDL-2008 reduction operators occupy the same unary position as `not`. -/
private partial def factor : P Unit := do
  let start := (← get).output.size
  if ["not", "abs", "and", "nand", "or", "nor", "xor", "xnor"].contains (← current).canonical then
    take; primary; wrap start .unaryExpr
  else
    primary
    if ← accept "**" then primary; wrap start .binaryExpr

/-- Keep the type mark and operand together inside a qualified allocator. -/
private partial def nameOrQualification : P Unit := do
  let start := (← get).output.size
  name
  if ← accept "'" then
    if !(← isAt "(") then fail "expected qualified expression"
    primary
    wrap start .qualifiedExpr

/-- Parse a primary, distinguishing aggregates from parenthesized expressions. -/
partial def primary : P Unit := do
  let t ← current
  if ← accept "new" then node .allocator nameOrQualification
  else if ← isAt "(" then
    let start := (← get).output.size
    expect "("
    association
    let mut aggregate := (← get).output.back!.children.any fun
      | .token t => t.text == "=>"
      | _ => false
    while ← accept "," do
      aggregate := true
      association
    expect ")"
    wrap start (if aggregate then .aggregate else .parenthesizedExpr)
  else if t.kind == .numeric then
    let start := (← get).output.size
    node .literal take
    if (← current).kind == .identifier then
      identifier
      wrap start .physicalLiteral
  else if t.kind == .string && ["(", ".", "[", "'"].contains (← look 1) then
    -- A quoted operator can also name its own declarative region (§8.3).
    name
  else if t.kind == .character || t.kind == .string || t.kind == .bitString || t.canonical == "null" then
    node .literal take
  else nameOrQualification

/-- Parentheses distinguish array element resolution from whole-object resolution. -/
private partial def elementResolution : P Unit := node .elementResolution do
  expect "("
  if ← isAt "(" then elementResolution
  else if [".", ")"].contains (← look 1) then name
  else
    repeat
      node .association do
        identifier
        if ← isAt "(" then elementResolution else name
      unless ← accept "," do break
  expect ")"

/-- Parse a subtype mark with optional resolution and range constraint. -/
partial def subtype : P Unit := node .subtypeIndication do
  let element ← isAt "("
  if element then elementResolution
  name
  -- A leading resolution function followed by the type mark.
  if !element && ((← current).kind == .identifier || (← current).kind == .extendedIdentifier) then name
  if ← accept "range" then discreteOrChoice

end

end LeanVHDL.VHDLFrontEnd.Grammar
