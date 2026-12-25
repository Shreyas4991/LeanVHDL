/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Parser.Specifications
import LeanVHDL.VHDLFrontEnd.Parser.Sequential

/-!
# Declarative parts and nested declarations

This module parses objects, types, subprograms and packages. Each declarative
part determines which items it admits. Package bodies, protected types and
subprograms may themselves contain declarations.
-/

namespace LeanVHDL.VHDLFrontEnd.Grammar

open CST

/-- Parse an object declaration, including an initializer or file open clause. -/
private def objectDeclaration (kind : Kind) : P Unit := node kind do
  discard (accept "shared")
  take
  identifiers
  expect ":"
  subtype
  if (← isAt "bus") || (← isAt "register") then take
  if ← accept ":=" then expression
  else if ← accept "open" then
    expression
    expect "is"
    expression
  else if ← accept "is" then expression
  expect ";"

/-- Read an identifier or character literal in an enumeration. -/
private def enumLiteral : P Unit := do
  if (← current).kind == .character then take else identifier

/-- Require the same constraint form on every dimension of an array. -/
private def arrayType : P Unit := node .arrayType do
  take
  expect "("
  discreteOrChoice
  let unbounded := (← get).output.back!.tokens.getLast?.any (·.text == "<>")
  while ← accept "," do
    discreteOrChoice
    if unbounded != (← get).output.back!.tokens.getLast?.any (·.text == "<>") then
      fail "array indices must be either all constrained or all unconstrained"
  expect ")"
  expect "of"
  subtype

/-- Read the nonempty list of record elements and the optional closing identifier. -/
private def recordType : P Unit := node .recordType do
  take
  if ← isAt "end" then fail "record type requires at least one element"
  while !(← isAt "end") do
    identifiers
    expect ":"
    subtype
    expect ";"
  expect "end"
  expect "record"
  optionalEndName

/-- Read a scalar range and any unit declarations that make it a physical type. -/
private def rangeType : P Unit := node .rangeType do
  take
  discreteOrChoice
  if ← accept "units" then node .physicalType do
    identifier
    expect ";"
    while !(← isAt "end") do
      identifier
      expect "="
      expression
      expect ";"
    expect "end"
    expect "units"
    optionalEndName

/-- Check the optional closing designator against the opening identifier or quoted operator. -/
private def subprogramEnd (designator : Token) : P Unit := do
  if !(← isAt ";") then
    let closing ← current
    let matchesName := if designator.kind == .string then
        closing.kind == .string && closing.text.toLower == designator.text.toLower
      else closing.canonical == designator.canonical
    if !matchesName then fail "closing subprogram designator does not match"
    take
  expect ";"

mutual

/-- A disconnection specification belongs to a declarative part that can
declare signals. Process, subprogram and package bodies exclude it. -/
partial def declarations (allowDisconnect : Bool) (packageHeader := false) : P Unit := do
  while !(← isAt "begin") && !(← isAt "end") do
    if !allowDisconnect && (← isAt "disconnect") then
      fail "disconnection specification is not permitted in this declarative part"
    declaration
    if packageHeader && (← get).output.back!.kind? == some .subprogramBody then
      fail "a subprogram body belongs in the package body"

/-- Dispatch a declarative item using its leading keyword. -/
partial def declaration : P Unit := do
  match (← current).canonical with
  | "signal" => objectDeclaration .signalDecl
  | "constant" => objectDeclaration .constantDecl
  | "variable" | "shared" => objectDeclaration .variableDecl
  | "file" => objectDeclaration .fileDecl
  | "component" => componentDeclaration
  | "group" => groupDeclaration
  | "subtype" => node .subtypeDecl do
    take
    identifier
    expect "is"
    subtype
    expect ";"
  | "type" => typeDeclaration
  | "function" | "procedure" | "pure" | "impure" => subprogram
  | "package" => packageUnit
  | "use" => contextItem
  | "for" => configurationSpecification
  | "disconnect" => disconnectionSpecification
  | "alias" => node .aliasDecl do
    take
    if (← current).kind == .string || (← current).kind == .character then take else identifier
    if ← accept ":" then subtype
    expect "is"
    name
    if ← isAt "[" then signature
    expect ";"
  | "attribute" => attributeDeclaration
  | _ => fail "expected a supported VHDL declaration"

/-- Parse a complete type definition or an incomplete type declaration. -/
private partial def typeDeclaration : P Unit := node .typeDecl do
  expect "type"
  identifier
  if ← accept ";" then return
  expect "is"
  match (← current).canonical with
  | "(" => node .enumerationType do
    expect "("
    enumLiteral
    while ← accept "," do enumLiteral
    expect ")"
  | "array" => arrayType
  | "record" => recordType
  | "access" => node .accessType do take; subtype
  | "file" => do
    take
    expect "of"
    name
    -- A selected or attributed type mark is legal. A final application
    -- would instead constrain the element inline (§5.5.1).
    if (← get).output.back!.children.any (·.kind? == some .appliedName) then
      fail "file elements require a type mark without an inline constraint"
  | "range" => rangeType
  | "protected" => protectedType
  | _ => fail "expected a supported type definition"
  expect ";"

/-- Restrict a protected type interface to its public members. Its body admits private declarations. -/
private partial def protectedType : P Unit := node .protectedType do
  take
  let body ← accept "body"
  if body then declarations false
  else
    while !(← isAt "end") do
      unless ["procedure", "function", "pure", "impure", "attribute", "use"].contains
          (← current).canonical do fail "expected protected type member"
      declaration
      if (← get).output.back!.kind? == some .subprogramBody then
        fail "subprogram body belongs in the protected type body"
  expect "end"
  expect "protected"
  if body then expect "body"
  optionalEndName

/-- Parse a subprogram, checking any repeated closing designator against the opening one. -/
private partial def subprogram : P Unit := do
  let outer := (← get).output.size
  if (← isAt "pure") || (← isAt "impure") then take
  let function ← accept "function"
  if !function then expect "procedure"
  let designator ← current
  if function && designator.kind == .string then take else identifier
  if (← isAt "is") && (← look 1) == "new" then
    take
    take
    name
    if ← isAt "[" then signature
    if ← isAt "generic" then mapClause true
    expect ";"
    wrap outer .subprogramDecl
    return
  if ← isAt "generic" then
    node .genericClause do
      take
      interfaceList true
    if ← isAt "generic" then mapClause true
  if ← accept "parameter" then interfaceList
  else if ← isAt "(" then interfaceList
  if function then expect "return"; subtype
  if ← accept ";" then wrap outer .subprogramDecl; return
  expect "is"
  declarations false
  expect "begin"
  sequentialStatements
  expect "end"
  discard (accept (if function then "function" else "procedure"))
  subprogramEnd designator
  wrap outer .subprogramBody

/-- Read a package declaration, package body or generic package instantiation. -/
partial def packageUnit : P Unit := do
  let start := (← get).output.size
  expect "package"
  let body ← accept "body"
  identifier
  expect "is"
  if ← accept "new" then
    name
    if ← isAt "generic" then mapClause true
    expect ";"
    wrap start .packageInstantiation
    return
  if !body && (← isAt "generic") then
    interfaceClause true
    if ← isAt "generic" then
      mapClause true
      expect ";"
  declarations (!body) (!body)
  expect "end"
  if ← accept "package" then
    if body then discard (accept "body")
  optionalEndName
  expect ";"
  wrap start (if body then .packageBody else .packageDecl)

end

end LeanVHDL.VHDLFrontEnd.Grammar
