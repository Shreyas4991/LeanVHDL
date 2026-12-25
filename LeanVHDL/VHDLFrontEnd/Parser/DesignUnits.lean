/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Parser.Concurrent

/-!
# Design files and library units

A design file consists of a sequence of design units. Each unit pairs its
context clause with an entity, architecture, package, configuration or
context declaration. Package syntax is shared with nested declarations.
-/

namespace LeanVHDL.VHDLFrontEnd.Grammar

open CST

/-- Read an entity with its interfaces, declarations and optional statements. -/
private def entityDeclaration : P Unit := node .entityDecl do
  take
  identifier
  expect "is"
  if ← isAt "generic" then interfaceClause true
  if ← isAt "port" then interfaceClause false
  declarations true
  if ← accept "begin" then concurrentStatements
  expect "end"
  discard (accept "entity")
  optionalEndName
  expect ";"

/-- Read an architecture and the name of its associated entity. -/
private def architectureBody : P Unit := node .architectureBody do
  take
  identifier
  expect "of"
  name
  expect "is"
  declarations true
  expect "begin"
  concurrentStatements
  expect "end"
  discard (accept "architecture")
  optionalEndName
  expect ";"

/-- Collect the clauses and references inside a named context. -/
private def contextDeclaration : P Unit := node .contextDecl do
  take
  identifier
  expect "is"
  while !(← isAt "end") do contextItem
  expect "end"
  discard (accept "context")
  optionalEndName
  expect ";"

/-- Read the configuration header, declarative items and outer block configuration. -/
private def configurationDeclaration : P Unit := node .configurationDecl do
  take
  identifier
  expect "of"
  name
  expect "is"
  configurationDeclarations
  configurationItem
  expect "end"
  discard (accept "configuration")
  optionalEndName
  expect ";"

/-- Choose the primary or secondary library unit after its context clause. -/
private def libraryUnit : P Unit := do
  match (← current).canonical with
  | "entity" => entityDeclaration
  | "architecture" => architectureBody
  | "package" => packageUnit
  | "context" => contextDeclaration
  | "configuration" => configurationDeclaration
  | _ => fail "expected entity, architecture, package, or context declaration"

/-- Attach context clauses to their units. A context declaration starts its own unit. -/
def designFile : P Unit := do
  if (← current).kind == .eof then fail "a design file requires at least one design unit"
  while (← current).kind != .eof do node .designUnit do
    node .contextClause do
      while (← isAt "library") || (← isAt "use") ||
          ((← isAt "context") && (← look 2) != "is") do contextItem
    libraryUnit

end LeanVHDL.VHDLFrontEnd.Grammar
