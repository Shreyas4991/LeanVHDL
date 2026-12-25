/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Parser.Interfaces

/-!
# Shared statement grammar

Sequential and concurrent statements share assertions, calls and assignment
syntax. IF and CASE also share their branch structure with generate statements.
The caller supplies the parser for each branch body so that this module can
describe the common syntax independently of either statement list.
-/

namespace LeanVHDL.VHDLFrontEnd.Grammar

open CST

/-- Parse the value of one transaction and its optional AFTER delay. -/
private def waveformElement : P Unit := node .waveformElement do
  expression
  if ← accept "after" then expression

/-- Read an UNAFFECTED waveform or a list of transactions in source order. -/
private def waveform : P Unit := node .waveform do
  if ← accept "unaffected" then return
  waveformElement
  while ← accept "," do waveformElement

/-- Parse a rejection limit with INERTIAL, an explicit mode or the default delay. -/
private def delayMechanism : P Unit := node .delayMechanism do
  if ← accept "reject" then expression; expect "inertial"
  else if !(← accept "transport") then discard (accept "inertial")

/-- A force mode applies to every alternative. An omitted mode depends on
the target declaration and is resolved during semantic analysis. -/
private def forceMode : P Unit := do
  if (← isAt "in") || (← isAt "out") then take

/-- A conditional force selects expressions. Only ordinary signal assignments
can contain delays or a comma-separated waveform. Release has no alternatives. -/
private def assignmentTail (concurrent : Bool) (isVariable : Bool := false) : P Unit := do
  if !concurrent && !isVariable && (← accept "release") then
    forceMode
    expect ";"
    return
  let forcing ← if concurrent || isVariable then pure false else accept "force"
  if forcing then forceMode
  if !isVariable && !forcing then
    if concurrent then discard (accept "guarded")
    delayMechanism
  repeat
    if isVariable || forcing then expression else waveform
    if !(← accept "when") then break
    expression
    if !(← accept "else") then break
  expect ";"

/-- Keep aggregate targets distinct from calls and ordinary names.
A parenthesized expression alone is not an assignment target. -/
private def assignmentTarget : P Bool := do
  if !(← isAt "(") then name; return false
  primary
  unless (← get).output.back!.kind? == some .aggregate do fail "expected an aggregate target"
  return true

/-- A concurrent selected assignment may place GUARDED before its delay mechanism.
The sequential form also permits variable targets and has no guard keyword. -/
def selectedAssignment (concurrent : Bool) : P Unit := node .selectedAssignment do
  expect "with"
  expression
  expect "select"
  discard (accept "?")
  discard assignmentTarget
  let isVariable ← if concurrent then pure false else accept ":="
  let mut expressions := isVariable
  if !isVariable then
    expect "<="
    if !concurrent && (← accept "force") then
      forceMode
      expressions := true
    else
      if concurrent then discard (accept "guarded")
      delayMechanism
  repeat
    if expressions then expression else waveform
    expect "when"
    discreteOrChoice
    while ← accept "|" do discreteOrChoice
    if !(← accept ",") then break
  expect ";"

/-- Use the tokens after the target to distinguish an assignment, instantiation or call. -/
def simpleStatement (concurrent : Bool) : P Unit := do
  let start := (← get).output.size
  let aggregate ← assignmentTarget
  if ← accept "<=" then assignmentTail concurrent; wrap start .signalAssignment
  else if ← accept ":=" then
    if concurrent then fail "variable assignments are sequential statements"
    assignmentTail false true
    wrap start .variableAssignment
  else if aggregate then fail "expected an assignment after an aggregate target"
  else if concurrent && ((← isAt "port") || (← isAt "generic")) then
    if ← isAt "generic" then mapClause true
    if ← isAt "port" then mapClause false
    expect ";"
    wrap start .instantiation
  else expect ";"; wrap start .procedureCall

/-- Parse an assertion with optional report and severity expressions. -/
def assertion : P Unit := node .assertionStmt do
  expect "assert"
  expression
  if ← accept "report" then expression
  if ← accept "severity" then expression
  expect ";"

/-- Parse IF, ELSIF and ELSE branches, using the supplied parser for each body. -/
def conditional (generate : Bool) (body : P Unit) : P Unit :=
  node (if generate then .ifGenerate else .ifStmt) do
    expect "if"
    if generate && (← look 1) == ":" then identifier; expect ":"
    expression
    expect (if generate then "generate" else "then")
    body
    while ← isAt "elsif" do node .elsifBranch do
      take
      if generate && (← look 1) == ":" then identifier; expect ":"
      expression
      expect (if generate then "generate" else "then")
      body
    if ← isAt "else" then node .elseBranch do
      take
      if generate then
        if (← look 1) == ":" then identifier; expect ":"
        expect "generate"
      body
    expect "end"
    expect (if generate then "generate" else "if")
    optionalEndName
    expect ";"

/-- Parse CASE alternatives and require matching question marks for a matching case. -/
def caseStatement (generate : Bool) (body : P Unit) : P Unit :=
  node (if generate then .caseGenerate else .caseStmt) do
    expect "case"
    let matching ← accept "?"
    if matching && generate then fail "case generate does not allow a matching selector"
    expression
    expect (if generate then "generate" else "is")
    if !(← isAt "when") then fail "expected a case alternative"
    while ← isAt "when" do node .caseAlternative do
      take
      if generate && (← look 1) == ":" then identifier; expect ":"
      discreteOrChoice
      while ← accept "|" do discreteOrChoice
      expect "=>"
      body
    expect "end"
    expect (if generate then "generate" else "case")
    if matching then expect "?"
    optionalEndName
    expect ";"

end LeanVHDL.VHDLFrontEnd.Grammar
