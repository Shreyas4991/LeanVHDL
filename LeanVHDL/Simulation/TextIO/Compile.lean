/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Bindings
import LeanVHDL.Simulation.Execute
import LeanVHDL.Simulation.TextIO.Codec

/-!
# Compiling STD.TEXTIO calls for simulation

The analyzer has already selected an overload, ordered the actuals and
inserted defaults. Each compiled instruction addresses the caller's local
variables through the ordinary assignment machinery. Only calls on INPUT
and OUTPUT can advance the stream state shared by processes in a run.
-/

namespace LeanVHDL.Simulation.TextIO

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic
open Compiler

/-- File objects are identified during compilation. No external name from
VHDL is interpreted as a filesystem path. -/
private def requireStream (ctx : Context) (arg : Expr) (expected : String) : Result Unit := do
  let library := ctx.kernel.design.program.behavior.library
  unless (denotedObject arg).bind (textIOName? library) == some expected do
    errorAt arg.origin .unsupported s!"expected STD.TEXTIO.{expected.toUpper}"

/-- READLINE consumes exactly one record, including an empty one. WRITELINE
and TEE leave the variable designating an empty string. -/
private def transfer (read : CompileRead) (ctx : Context) (name : String) (file line : Expr)
    (origin : Origin) : Compile Instruction := do
  let input := name == "readline"
  requireStream ctx file (if input then "input" else "output")
  let target ← variableTarget read ctx line
  let load ← read ctx line
  return .store fun snapshot locals => do
    let write ← target snapshot locals
    let streams := (← get).streams
    if input then
      let record :: tail := streams.remaining
        | errorAt origin .invalidLiteral "READLINE at end of STD.TEXTIO.INPUT"
      if record.length > streams.maxLength then
        errorAt origin .invalidLiteral "TEXTIO line length limit exceeded"
      if record.toList.any (fun c => c.toNat > 255 || c == '\n' || c == '\r') then
        errorAt origin .invalidLiteral "expected one record of VHDL CHARACTER values"
      modify fun state => {state with streams.remaining := tail}
      return ← write (characters record) (← flushLocals locals)
    let record ← lineText (← load snapshot locals) origin
    -- TEE writes both payloads before either newline. Here the two
    -- destinations are the same stream, so the second record is empty.
    let written ← if name == "tee" then do
      if 2 * record.length > streams.maxLength then
        errorAt origin .invalidLiteral "TEXTIO line length limit exceeded"
      pure ((streams.written.push (record ++ record)).push "")
    else pure (streams.written.push record)
    modify fun state => {state with streams.written := written}
    liftM <| write (characters "") (← flushLocals locals)

/-- Append a field after checking the space left in this LINE. -/
private def appendField (read : CompileRead) (ctx : Context) (name : String)
    (line value : Expr) (options : List Expr) (origin : Origin) : Compile Instruction := do
  let target ← variableTarget read ctx line
  let load ← read ctx line
  let field ← read ctx value
  let params ← options.mapM (read ctx)
  return .store fun snapshot locals => do
    let write ← target snapshot locals
    let text ← lineText (← load snapshot locals) origin
    let data ← field snapshot locals
    let side :: width :: extra ← params.mapM (· snapshot locals)
      | errorAt origin .invalidCore "missing WRITE defaults"
    let limit := (← get).streams.maxLength - text.length
    let raw ← formatField name value.type data extra limit origin
    let formatted ← justify raw side width limit origin
    liftM <| write (characters (text ++ formatted)) (← flushLocals locals)

/-- READ takes VALUE in mode OUT. As for an ordinary procedure, initialize
the formal from its own subtype. Only array bounds come from the actual. -/
private def outputDefault (ctx : Context) (value : Expr) : Result Value := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let sid := library.types[value.type.index]!.firstSubtype
  let inferred := (denotedObject value).bind (ctx.objects.lookup ·)
  let subtype ← Concurrent.specialize design ctx.owner sid
    (inferred.orElse fun _ => (Concurrent.inferExpressionSubtype design ctx.owner value).toOption)
  let some initial ← Concurrent.initialDefault design ctx.owner subtype
    | errorAt value.origin .unsupported "READ requires a definite destination"
  return initial

/-- Capture all targets before modifying any variables. STD.TEXTIO preserves
a failed field. IEEE logic procedures consume through the invalid character
and report an error when the caller omits GOOD. -/
private def consumeField (read : CompileRead) (ctx : Context) (name : String)
    (line value : Expr) (status : Option Expr) (origin : Origin) : Compile Instruction := do
  let lineTarget ← variableTarget read ctx line
  let valueTarget ← variableTarget read ctx value
  let statusTarget ← status.mapM (variableTarget read ctx)
  let load ← read ctx line
  let initial ← outputDefault ctx value
  return .store fun snapshot locals => do
    let setLine ← lineTarget snapshot locals
    let setValue ← valueTarget snapshot locals
    let setStatus ← statusTarget.mapM (· snapshot locals)
    let text ← lineText (← load snapshot locals) origin
    let locals ← flushLocals locals
    if let some rest := truncatedField? name value.type initial text then
      let locals ← setValue initial locals
      let locals ← setLine (characters rest) locals
      if let some write := setStatus then return ← write (boolValue false) locals
      let pkg := if value.type == Builtin.signed then "NUMERIC_STD" else "NUMERIC_BIT"
      recordMessage snapshot.now .assertion .error
        s!"{pkg}.{name.toUpper} Error: Signed vector truncated" origin
      return locals
    if value.type == Builtin.logic || Builtin.logicArray value.type then
      let (data, rest) := readLogic name initial text (value.type == Builtin.signed)
      let locals ← setValue (data.getD initial) locals
      let locals ← setLine (characters rest) locals
      if let some write := setStatus then
        return ← write (boolValue data.isSome) locals
      if data.isNone then
        recordMessage snapshot.now .report .error
          s!"STD_LOGIC_1164.{name.toUpper} failed to read a logic field" origin
      return locals
    let some (data, rest, count) := parseField name value.type initial text
      | match setStatus with
        | some write => do
          let locals ← setValue initial locals
          liftM <| write (.enumeration 0) locals
        | none => do
          let library := ctx.kernel.design.program.behavior.library
          let field := match name with
            | "hread" => "hexa bit_vector"
            | "oread" => "octal bit_vector"
            | _ => library.types[value.type.index]!.name.toLower
          recordMessage snapshot.now .assertion .failure (field ++ " read failure") origin
          liftM <| setValue initial locals
    let locals ← setValue data locals
    let locals ← setLine (characters rest) locals
    if let some write := setStatus then
      return ← write (if name == "sread" then .number count else .enumeration 1) locals
    return locals

/-- Compile a procedure whose declaring package has been checked by identity. -/
def procedure (read : CompileRead) (ctx : Context) (name : String) (args : List Expr)
    (origin : Origin) : Compile Instruction := do
  match name, args with
  | "deallocate", [line] => do
    let target ← variableTarget read ctx line
    return .store fun snapshot locals => do
      let write ← target snapshot locals
      liftM <| write .null_ (← flushLocals locals)
  | "readline", [file, line] | "writeline", [file, line] | "tee", [file, line] =>
    transfer read ctx name file line origin
  | "write", l :: v :: opts | "owrite", l :: v :: opts | "hwrite", l :: v :: opts =>
    appendField read ctx name l v opts origin
  | "read", l :: v :: xs | "oread", l :: v :: xs | "hread", l :: v :: xs | "sread", l :: v :: xs =>
    consumeField read ctx name l v xs.head? origin
  | _, _ => errorAt origin .unsupported s!"unsupported STD.TEXTIO procedure {name}"

/-- ENDFILE inspects the live cursor without consuming a record. JUSTIFY
uses the same field-width checks as WRITE. -/
def function (read : CompileRead) (ctx : Context) (name : String) (args : List Expr)
    (origin : Origin) : Compile ReadValue := do
  match name, args with
  | "endfile", [file] =>
    requireStream ctx file "input"
    return fun _ _ => do
      return .enumeration (if (← get).streams.remaining.isEmpty then 1 else 0)
  | "justify", [value, side, width] =>
    let load ← read ctx value
    let direction ← read ctx side
    let size ← read ctx width
    return fun snapshot locals => do
      let text ← lineText (← load snapshot locals) origin
      let result ← justify text (← direction snapshot locals) (← size snapshot locals)
        (← get).streams.maxLength origin
      return characters result
  | _, _ => errorAt origin .unsupported s!"unsupported STD.TEXTIO function {name}"

end LeanVHDL.Simulation.TextIO
