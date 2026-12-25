/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Parser.Interfaces

/-!
# Specifications and configuration items

Attribute, group and disconnection specifications refer to existing declarations.
Configurations share their use clauses, attributes and groups with declarative
parts. Nested FOR items describe the hierarchy of component and block bindings.
-/

namespace LeanVHDL.VHDLFrontEnd.Grammar

open CST

/-- Parse a library clause, use clause or context reference with its names. -/
def contextItem : P Unit := do
  let keyword := (← current).canonical
  let kind := match keyword with
    | "library" => Kind.libraryClause
    | "use" => .useClause
    | _ => .contextReference
  node kind do
    take
    name
    while ← accept "," do name
    expect ";"

/-- Parse an attribute declaration or a specification with a list of entity designators. -/
def attributeDeclaration : P Unit := node .attributeDecl do
  take
  identifier
  if ← accept ":" then name
  else
    expect "of"
    if (← isAt "all") || (← isAt "others") then take
    else
      repeat
        name
        if ← isAt "[" then signature
        if !(← accept ",") then break
    expect ":"
    take
    expect "is"
    expression
  expect ";"

/-- A template specifies entity classes. Only the last class can
repeat. A declaration gives the constituents of a named instance. -/
def groupDeclaration : P Unit := do
  let template ← look 2
  node (if template == "is" then .groupTemplate else .groupDecl) do
    expect "group"
    identifier
    if ← accept "is" then
      expect "("
      repeat
        unless ["entity", "architecture", "configuration", "procedure", "function",
            "package", "type", "subtype", "constant", "signal", "variable", "component",
            "label", "literal", "units", "group", "file"].contains (← current).canonical do
          fail "expected an entity class"
        take
        if ← accept "<>" then break
        unless ← accept "," do break
    else
      expect ":"
      node .name do
        identifier
        while ← accept "." do identifier
      expect "("
      repeat
        if (← current).kind == .character then node .name take else name
        unless ← accept "," do break
    expect ")"
    expect ";"

/-- Read an explicit signal list or wildcard, followed by its type mark and delay. -/
def disconnectionSpecification : P Unit := node .disconnectionSpec do
  take
  if (← isAt "all") || (← isAt "others") then take
  else
    name
    while ← accept "," do name
  expect ":"
  name
  expect "after"
  expression
  expect ";"

/-- Read the entity aspect and maps of a component binding through the semicolon. -/
private def bindingIndication : P Unit := node .bindingIndication do
  if ← accept "use" then
    if (← isAt "entity") || (← isAt "configuration") then take; name
    else expect "open"
  else if !(← isAt "generic") && !(← isAt "port") then
    fail "binding indication requires an entity aspect or a map"
  if ← isAt "generic" then mapClause true
  if ← isAt "port" then mapClause false
  expect ";"

/-- Parse instance names or the ALL or OTHERS alternative. -/
private def instantiationList : P Unit := node .instantiationList do
  if (← isAt "all") || (← isAt "others") then take
  else
    name
    while ← accept "," do name

/-- Read a declarative binding and its optional END FOR terminator. -/
def configurationSpecification : P Unit := node .configurationSpec do
  expect "for"
  instantiationList
  expect ":"
  name
  bindingIndication
  if (← isAt "end") && (← look 1) == "for" then
    take
    take
    expect ";"

/-- A configuration admits USE clauses, attribute specifications and
group declarations. Attribute declarations and group templates are excluded. -/
def configurationDeclarations : P Unit := do
  repeat
    match (← current).canonical with
    | "use" => contextItem
    | "attribute" =>
      unless (← look 2) == "of" do fail "expected an attribute specification"
      attributeDeclaration
    | "group" =>
      unless (← look 2) == ":" do fail "expected a group declaration"
      groupDeclaration
    | _ => break

/-- Distinguish a component configuration from a block by the colon after its instance list. -/
partial def configurationItem : P Unit := do
  let start := (← get).output.size
  expect "for"
  instantiationList
  if ← accept ":" then
    name
    if (← isAt "use") || (← isAt "generic") || (← isAt "port") then bindingIndication
    if ← isAt "for" then configurationItem
    expect "end"
    expect "for"
    expect ";"
    wrap start .componentConfiguration
  else
    while !(← isAt "end") do
      if ← isAt "use" then contextItem else configurationItem
    expect "end"
    expect "for"
    expect ";"
    wrap start .blockConfiguration

end LeanVHDL.VHDLFrontEnd.Grammar
