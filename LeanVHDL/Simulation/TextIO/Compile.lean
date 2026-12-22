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
variables through the ordinary assignment machinery. Standard and named files share the same record transfer operations.
-/

namespace LeanVHDL.Simulation.TextIO

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic
open Compiler

/-- READLINE consumes a record. WRITELINE and TEE leave a LINE designating
an empty string. With TEE to OUTPUT both writes precede both line endings. -/
private def transfer (read : CompileRead) (ctx : Context) (name : String) (file line : Expr)
    (origin : Origin) : Compile Instruction := do
  let handle ← fileHandle ctx file
  let target ← variableTarget read ctx line
  let load ← read ctx line
  return .store fun snapshot locals => do
    let key ← handle locals
    let write ← target snapshot locals
    let old ← load snapshot locals
    let limit := (← get).storage.maxLength
    let input := name == "readline"
    let record ← if input then lineText (← FileIO.read key origin) origin
      else readLineValue old origin
    let doubled := name == "tee" && key == FileIO.output
    if record.length * (if doubled then 2 else 1) > limit then
      errorAt origin .invalidLiteral "TEXTIO line length limit exceeded"
    unless input do
      FileIO.write key (characters (if doubled then record ++ record else record)) origin
      if name == "tee" then
        FileIO.write FileIO.output (characters (if doubled then "" else record)) origin
    deallocate old origin
    write (← newLine (if input then record else "")) (← flushLocals locals)

/-- Append a field after checking the space left in this LINE. -/
private def appendField (read : CompileRead) (ctx : Context) (name : String)
    (line value : Expr) (options : List Expr) (origin : Origin) : Compile Instruction := do
  let target ← variableTarget read ctx line
  let load ← read ctx line
  let field ← read ctx value
  let params ← options.mapM (read ctx)
  return .store fun snapshot locals => do
    let write ← target snapshot locals
    let old ← load snapshot locals
    let text ← readLineValue old origin
    let data ← field snapshot locals
    let side :: width :: extra ← params.mapM (· snapshot locals)
      | errorAt origin .invalidCore "missing WRITE defaults"
    let limit := (← get).storage.maxLength - text.length
    let raw ← formatField name value.type data extra limit origin
    let formatted ← justify raw side width limit origin
    write (← replaceLine old (text ++ formatted) origin) (← flushLocals locals)

/-- READ initializes its OUT formal from the formal subtype. The actual
supplies only the length, which can change on each call to a slice. -/
private def outputDefault (ctx : Context) (value : Expr) :
    Result (CapturedVariable → Runtime Value) := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let type := library.types[value.type.index]!
  let element := match type.shape with
    | .array [_] sid => some sid
    | _ => none
  let subtype ← Concurrent.specialize design ctx.owner (element.getD type.firstSubtype)
  let some initial ← Concurrent.initialDefault design ctx.owner subtype
    | errorAt value.origin .unsupported "READ requires a definite destination"
  if element.isNone then return fun _ => pure initial
  return fun destination => do
    let .array items ← destination.load
      | errorAt value.origin .invalidCore "READ expected an array destination"
    return .array (List.replicate items.length initial)

/-- Capture all targets before modifying any variables. STD.TEXTIO preserves
a failed field. IEEE logic procedures consume through the invalid character
and report an error when the caller omits GOOD. -/
private def consumeField (read : CompileRead) (ctx : Context) (name : String)
    (line value : Expr) (status : Option Expr) (origin : Origin) : Compile Instruction := do
  let lineTarget ← variableTarget read ctx line
  let valueTarget ← captureVariable read ctx value
  let statusTarget ← status.mapM (variableTarget read ctx)
  let load ← read ctx line
  let defaultFor ← outputDefault ctx value
  return .store fun snapshot locals => do
    let setLine ← lineTarget snapshot locals
    let destination ← valueTarget snapshot locals
    let setValue := destination.write
    let initial ← defaultFor destination
    let setStatus ← statusTarget.mapM (· snapshot locals)
    let old ← load snapshot locals
    let text ← readLineValue old origin
    let locals ← flushLocals locals
    if let some rest := truncatedField? name value.type initial text then
      let locals ← setValue initial locals
      let locals ← setLine (← replaceLine old rest origin true) locals
      if let some write := setStatus then return ← write (boolValue false) locals
      let pkg := if value.type == Builtin.signed then "NUMERIC_STD" else "NUMERIC_BIT"
      recordMessage snapshot.now .assertion .error
        s!"{pkg}.{name.toUpper} Error: Signed vector truncated" origin
      return locals
    if value.type == Builtin.logic || Builtin.logicArray value.type then
      let (data, rest) := readLogic name initial text (value.type == Builtin.signed)
      let locals ← setValue (data.getD initial) locals
      let locals ← setLine (← replaceLine old rest origin true) locals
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
          write (.enumeration 0) locals
        | none => do
          let library := ctx.kernel.design.program.behavior.library
          let field := match name with
            | "hread" => "hexa bit_vector"
            | "oread" => "octal bit_vector"
            | _ => library.types[value.type.index]!.name.toLower
          recordMessage snapshot.now .assertion .failure (field ++ " read failure") origin
          setValue initial locals
    let locals ← setValue data locals
    let locals ← setLine (← replaceLine old rest origin true) locals
    if let some write := setStatus then
      return ← write (if name == "sread" then .number count else .enumeration 1) locals
    return locals

/-- Compile a procedure whose declaring package has been checked by identity. -/
def procedure (read : CompileRead) (ctx : Context) (name : String) (args : List Expr)
    (origin : Origin) : Compile Instruction := do
  match name, args with
  | "readline", [file, line] | "writeline", [file, line] | "tee", [file, line] =>
    transfer read ctx name file line origin
  | "write", l :: v :: opts | "owrite", l :: v :: opts | "hwrite", l :: v :: opts =>
    appendField read ctx name l v opts origin
  | "read", l :: v :: xs | "oread", l :: v :: xs | "hread", l :: v :: xs | "sread", l :: v :: xs =>
    consumeField read ctx name l v xs.head? origin
  | _, _ => errorAt origin .unsupported s!"unsupported STD.TEXTIO procedure {name}"

/-- JUSTIFY
uses the same field-width checks as WRITE. -/
def function (read : CompileRead) (ctx : Context) (name : String) (args : List Expr)
    (origin : Origin) : Compile ReadValue := do
  match name, args with
  | "justify", [value, side, width] =>
    let load ← read ctx value
    let direction ← read ctx side
    let size ← read ctx width
    return fun snapshot locals => do
      let text ← lineText (← load snapshot locals) origin
      let result ← justify text (← direction snapshot locals) (← size snapshot locals)
        (← get).storage.maxLength origin
      return characters result
  | _, _ => errorAt origin .unsupported s!"unsupported STD.TEXTIO function {name}"

end LeanVHDL.Simulation.TextIO
