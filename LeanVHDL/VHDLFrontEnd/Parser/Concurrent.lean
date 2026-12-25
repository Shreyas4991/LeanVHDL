/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Parser.Declarations

/-!
# Concurrent statements and generate bodies

Processes, blocks, instantiations and generate statements make up concurrent
regions. A process switches to the sequential grammar after BEGIN. Blocks
and generate alternatives recursively contain concurrent regions.
-/

namespace LeanVHDL.VHDLFrontEnd.Grammar

open CST

/-- Include a leading POSTPONED token in the statement node built by a shared parser. -/
private def flattenPostponed (start : Nat) : P Unit := do
  let last := (← get).output.back!
  modify fun state => {state with output := state.output.pop}
  for child in last.children do modify fun state => {state with output := state.output.push child}
  wrap start (last.kind?.getD .procedureCall)

/-- Read a process and its sensitivity list, retaining any opening POSTPONED token. -/
private def processStatement (start : Nat) (postponed : Bool) : P Unit := do
  take
  if ← isAt "(" then node .sensitivityList do
    expect "("
    if !(← accept "all") then
      name
      while ← accept "," do name
    expect ")"
  discard (accept "is")
  declarations false
  expect "begin"
  sequentialStatements
  expect "end"
  if postponed then discard (accept "postponed")
  expect "process"
  optionalEndName
  expect ";"
  wrap start .processStmt

/-- Read an explicitly named entity, component or configuration and its maps. -/
private def instantiation : P Unit := node .instantiation do
  take
  name
  if ← isAt "generic" then mapClause true
  if ← isAt "port" then mapClause false
  expect ";"

mutual

/-- Read concurrent statements up to a generate alternative or enclosing terminator. -/
partial def concurrentStatements : P Unit := node .concurrentStatements do
  while !(["end", "elsif", "else", "when"].contains (← current).canonical) do concurrent

/-- Parse one concurrent statement, preserving labels and postponed execution. -/
partial def concurrent : P Unit := do
  if (← look 1) == ":" then node .labelledStmt do
    identifier
    expect ":"
    concurrent
  else
    let concurrentStart := (← get).output.size
    let postponed ← accept "postponed"
    match (← current).canonical with
    | "process" => processStatement concurrentStart postponed
    | "for" => forGenerate
    | "if" => conditional true generateBody
    | "case" => caseStatement true generateBody
    | "block" => blockStatement
    | "entity" | "component" | "configuration" => instantiation
    | keyword =>
      match keyword with
      | "assert" => assertion
      | "with" => selectedAssignment true
      | _ => simpleStatement true
      if postponed then flattenPostponed concurrentStart

/-- Parse a generate loop with its parameter and discrete range. -/
private partial def forGenerate : P Unit := node .forGenerate do
  take
  identifier
  expect "in"
  discreteOrChoice
  expect "generate"
  generateBody
  expect "end"
  expect "generate"
  optionalEndName
  expect ";"

/-- Read a block with its optional guard, interfaces and local declarations. -/
private partial def blockStatement : P Unit := node .blockStmt do
  take
  if ← isAt "(" then expect "("; expression; expect ")"
  discard (accept "is")
  if ← isAt "generic" then
    interfaceClause true
    if ← isAt "generic" then mapClause true; expect ";"
  if ← isAt "port" then
    interfaceClause false
    if ← isAt "port" then mapClause false; expect ";"
  declarations true
  expect "begin"
  concurrentStatements
  expect "end"
  expect "block"
  optionalEndName
  expect ";"

/-- Collect local declarations, concurrent statements and any explicit body ending. -/
private partial def generateBody : P Unit := do
  if ["signal", "constant", "variable", "type", "subtype", "component", "function",
      "procedure", "use", "disconnect", "group", "attribute", "alias"].contains
      (← current).canonical then
    declarations true
    expect "begin"
  else discard (accept "begin")
  concurrentStatements
  if (← isAt "end") && (← look 1) != "generate" then
    take
    optionalEndName
    expect ";"

end

end LeanVHDL.VHDLFrontEnd.Grammar
