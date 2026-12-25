/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Parser.Expressions

/-!
# Interfaces and association maps

Generic clauses, port clauses and subprogram parameters share the interface
list grammar. Generic lists can introduce types, packages and subprograms.
Component declarations use the same headers as entity declarations.
-/

namespace LeanVHDL.VHDLFrontEnd.Grammar

open CST

/-- A generic argument can be an expression or a subtype indication.
Keep a bare name or application as an expression until the formal is
known. A resolution indication or scalar RANGE needs the subtype parser. -/
private def genericArgument : P Unit := do
  let start ← get
  match expression.run start with
  | .ok (_, parsed) =>
    let next := parsed.tokens[parsed.position]!
    if next.canonical == "range" || [.identifier, .extendedIdentifier].contains next.kind then
      subtype
    else set parsed
  | .error diagnostic =>
    if ← isAt "(" then subtype else throw diagnostic

/-- Only the outer arrow separates a formal from its actual. An aggregate
inside the argument may contain its own named choices. -/
private def genericAssociation : P Unit := node .association do
  if ← isAt "open" then node .choice take
  else
    let start ← get
    genericArgument
    if ← isAt "=>" then
      if (← get).output.back?.any (·.kind? == some .subtypeIndication) then
        set start
        fail "expected a formal designator"
      take
      unless ← accept "open" do genericArgument

/-- Parse the same generic association syntax for source and CLI inputs. -/
def genericAssociations : P Unit :=
  associationList genericAssociation

/-- The box and default forms are specific to interface package generic maps. -/
private def interfacePackage : P Unit := node .interfacePackage do
  expect "package"
  identifier
  expect "is"
  expect "new"
  name
  node .genericMap do
    expect "generic"
    expect "map"
    if (← isAt "(") && ["<>", "default"].contains (← look 1) then
      take
      take
      expect ")"
    else genericAssociations

mutual

/-- A generic list may also introduce a formal package. -/
partial def interfaceList (isGeneric : Bool := false) : P Unit := node .parameterList do
  expect "("
  interface isGeneric
  while ← accept ";" do
    if ← isAt ")" then fail "trailing ';' is not permitted in an interface list"
    interface isGeneric
  expect ")"

/-- The subprogram specification in a generic list has no trailing
semicolon. Its default is either a selected name or a box (§6.5.4). -/
private partial def interfaceSubprogram : P Unit := node .interfaceSubprogram do
  let purity := (← isAt "pure") || (← isAt "impure")
  if purity then take
  let function ← accept "function"
  if !function then
    if purity then fail "purity applies only to functions"
    expect "procedure"
  if function && (← current).kind == .string then take else identifier
  if ← accept "parameter" then interfaceList
  else if ← isAt "(" then interfaceList
  if function then expect "return"; name
  if ← accept "is" then
    if !(← accept "<>") then name

/-- Parse one interface declaration, retaining its object class and mode. -/
private partial def interface (isGeneric : Bool) : P Unit := node .interfaceDecl do
  if isGeneric && (← isAt "type") then
    node .interfaceType do take; identifier
    return
  if isGeneric && ["pure", "impure", "function", "procedure"].contains (← current).canonical then
    interfaceSubprogram
    return
  if isGeneric && (← isAt "package") then
    interfacePackage
    return
  if ["signal", "constant", "variable", "file"].contains (← current).canonical then take
  identifiers
  expect ":"
  if ["in", "out", "inout", "buffer", "linkage"].contains (← current).canonical then take
  subtype
  discard (accept "bus")
  if ← accept ":=" then expression

end

/-- Parse the generic or port header and its terminating semicolon. -/
def interfaceClause (isGeneric : Bool) : P Unit :=
  node (if isGeneric then .genericClause else .portClause) do
    expect (if isGeneric then "generic" else "port")
    interfaceList isGeneric
    expect ";"

/-- Parse a generic or port map and select the corresponding actual syntax. -/
def mapClause (generic : Bool) : P Unit := node (if generic then .genericMap else .portMap) do
  expect (if generic then "generic" else "port")
  expect "map"
  if generic then genericAssociations else associations true

/-- Read the optional generic and port clauses of a component. -/
def componentDeclaration : P Unit := node .componentDecl do
  take
  identifier
  discard (accept "is")
  if ← isAt "generic" then interfaceClause true
  if ← isAt "port" then interfaceClause false
  expect "end"
  expect "component"
  optionalEndName
  expect ";"

end LeanVHDL.VHDLFrontEnd.Grammar
