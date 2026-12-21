/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.TextIO.Compile

/-!
# Fixed-point procedures in a simulation process

ADD_CARRY writes two output variables. TEXTIO reads and writes a field
using the actual range of the fixed-point operand. Each operation captures
the caller's variable destinations before committing its outputs.
-/

namespace LeanVHDL.Simulation.Compiler

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Load a word with the binary point of its actual object or function result. -/
private def fixedReader (compile : CompileOperand) (ctx : Context) (arg : Expr) :
    Compile (Snapshot → Locals → Runtime Fixed.Word) := do
  let library := ctx.kernel.design.program.behavior.library
  let load ← compile ctx arg
  return fun snapshot locals => do
    let value ← load snapshot locals
    let input ← Concurrent.fixedInput library arg.type value.value value.indices arg.origin
    match input.word with
    | .ok word => return word
    | .error message => errorAt arg.origin .typeMismatch message

/-- Produce a sum at the common quantum and a separate high bit. -/
private def carryInstruction (compile : CompileOperand) (ctx : Context) (args : List Expr)
    (origin : Origin) : Compile Instruction := do
  let [l, r, c, sum, carry] := args | errorAt origin .invalidCore "invalid ADD_CARRY call"
  let read := contents compile
  let a ← fixedReader compile ctx l
  let b ← fixedReader compile ctx r
  let load ← read ctx c
  let target ← variableTarget read ctx sum
  let output ← variableTarget read ctx carry
  let some signed := Fixed.signed? ctx.kernel.design.program.behavior.library l.type
    | errorAt l.origin .invalidCore "expected a fixed-point operand"
  return .store fun snapshot locals => do
    let lhs ← a snapshot locals
    let rhs ← b snapshot locals
    let input ← load snapshot locals
    let setSum ← target snapshot locals
    let setCarry ← output snapshot locals
    match Fixed.addCarry signed lhs rhs input with
    | .error message => errorAt origin .invalidLiteral message
    | .ok (result, high) =>
      let updated ← setSum (.array result.bits) (← flushLocals locals)
      liftM (setCarry high updated)

/-- Format an aligned field or consume its digits from a LINE. An invalid
read returns GOOD = false when provided, otherwise it reports an error. -/
def fixedProcedure (compile : CompileOperand) (ctx : Context) (name : String) (args : List Expr)
    (origin : Origin) : Compile Instruction := do
  if name == "add_carry" then return ← carryInstruction compile ctx args origin
  let line :: value :: more := args | errorAt origin .invalidCore "missing fixed-point I/O operands"
  let read := contents compile
  let some signed := Fixed.signed? ctx.kernel.design.program.behavior.library value.type
    | errorAt value.origin .invalidCore "expected a fixed-point field"
  let target ← variableTarget read ctx line
  let source ← read ctx line
  let word ← fixedReader compile ctx value
  if name.endsWith "write" then
    let params ← more.mapM (read ctx)
    return .store fun snapshot locals => do
      let write ← target snapshot locals
      let text ← TextIO.lineText (← source snapshot locals) origin
      let field ← word snapshot locals
      let [side, width] ← params.mapM (· snapshot locals)
        | errorAt origin .invalidCore "missing WRITE parameters"
      let limit := (← get).streams.maxLength - text.length
      let raw ← match Fixed.formatText name signed field with
        | .ok data => pure data
        | .error e => errorAt origin .invalidLiteral e
      let formatted ← TextIO.justify raw side width limit origin
      liftM (write (TextIO.characters (text ++ formatted)) (← flushLocals locals))
  unless name.endsWith "read" do errorAt origin .unsupported s!"unknown fixed-point procedure {name}"
  let dest ← variableTarget read ctx value
  let status ← more.head?.mapM (variableTarget read ctx)
  return .store fun snapshot locals => do
    let setLine ← target snapshot locals
    let setValue ← dest snapshot locals
    let setGood ← status.mapM (· snapshot locals)
    let text ← TextIO.lineText (← source snapshot locals) origin
    let f := (← word snapshot locals).format
    let (result, rest) := Fixed.readText name signed f text
    let bits := (result.map (·.bits)).getD (List.replicate f.width (Fixed.bit .u))
    let updated ← setValue (.array bits) (← flushLocals locals)
    let updated ← setLine (TextIO.characters rest) updated
    if let some set := setGood then return ← set (boolValue result.isSome) updated
    if result.isNone then
      recordMessage snapshot.now .report .error s!"{name.toUpper} failed to read a fixed-point value" origin
    return updated

end LeanVHDL.Simulation.Compiler
