/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Parser.Statements

/-!
# Sequential statements

Processes and subprogram bodies contain sequential statements. A nested loop
or branch parses its own statement list and leaves the closing keyword for
the enclosing production.
-/

namespace LeanVHDL.VHDLFrontEnd.Grammar

open CST

/-- Parse the sensitivity, condition and timeout of a WAIT statement. -/
private def waitStatement : P Unit := node .waitStmt do
  take
  if ← accept "on" then
    name
    while ← accept "," do name
  if ← accept "until" then expression
  if ← accept "for" then expression
  expect ";"

mutual

/-- Collect sequential statements up to the next branch or enclosing terminator. -/
partial def sequentialStatements : P Unit := node .sequentialStatements do
  while !(["end", "else", "elsif", "when"].contains (← current).canonical) do sequential

/-- Parse one sequential statement, including its optional label. -/
partial def sequential : P Unit := do
  if (← look 1) == ":" then node .labelledStmt do
    identifier; expect ":"; sequential
  else match (← current).canonical with
  | "if" => conditional false sequentialStatements
  | "case" => caseStatement false sequentialStatements
  | "for" | "while" | "loop" => node .loopStmt do
    if ← accept "for" then identifier; expect "in"; discreteOrChoice
    else if ← accept "while" then expression
    expect "loop"
    sequentialStatements
    expect "end"
    expect "loop"
    optionalEndName
    expect ";"
  | "wait" => waitStatement
  | "assert" => assertion
  | "report" => node .reportStmt do
    take; expression
    if ← accept "severity" then expression
    expect ";"
  | "null" => node .nullStmt do take; expect ";"
  | "return" => node .returnStmt do
    take
    if !(← isAt ";") then expression
    expect ";"
  | "next" | "exit" => do
    let k := if (← isAt "next") then Kind.nextStmt else Kind.exitStmt
    node k do
      take
      optionalEndName
      if ← accept "when" then expression
      expect ";"
  | "with" => selectedAssignment false
  | _ => simpleStatement false

end

end LeanVHDL.VHDLFrontEnd.Grammar
