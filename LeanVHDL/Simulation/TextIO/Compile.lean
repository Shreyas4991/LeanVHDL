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
    let text ← if name == "readline" then pure "" else readLineValue old origin
    let record ← FileIO.transfer (FileStore.transferLine name key text limit origin)
    deallocate old origin
    write (← newLine record) (← flushLocals locals)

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
    let limit := (← get).storage.maxLength - text.length
    let options ← params.mapM (· snapshot locals)
    let formatted ← TextFields.render name value.type data options limit origin
    write (← replaceLine old (text ++ formatted) origin) (← flushLocals locals)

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
    let library := ctx.kernel.design.program.behavior.library
    let field := TextFields.consume name value.type library.types[value.type.index]!.name initial text
    let mut locals ← setValue field.value locals
    if let some rest := field.rest then
      locals ← setLine (← replaceLine old rest origin true) locals
    if let some write := setStatus then return ← write field.status locals
    if let some message := field.message then
      recordMessage snapshot.now (if field.assertion then .assertion else .report)
        (if field.failure then .failure else .error) message origin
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
