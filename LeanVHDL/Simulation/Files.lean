/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Bindings

/-!
# Compiling VHDL file operations

The file type determines the implicit READ and WRITE profiles. Calls
through a file formal retain the caller's handle. The external name is
evaluated only at an open, and an unsuccessful status-returning open
leaves both the connection and the file contents unchanged.
-/

namespace LeanVHDL.Simulation.Compiler

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Return a status if requested, otherwise diagnose an unsuccessful open. -/
private def openExternal (key : Nat) (name mode : Value) (site : Origin) (checked : Bool) :
    Runtime Value := do
  let name ← TextIO.lineText name site
  let (storage, status) := (← get).storage.openFile key name mode
  if checked && status != 0 then
    let reason := (["OPEN_OK", "STATUS_ERROR", "NAME_ERROR", "MODE_ERROR"][status]?).getD "invalid status"
    errorAt site .invalidBinding s!"FILE_OPEN {reason} for '{name}'"
  modify fun state => {state with storage}
  return .enumeration status

/-- Prepare a declaration's implicit open, including the default READ_MODE. -/
def fileInitializer (read : CompileRead) (ctx : Context) (opening : Option FileOpening) :
    Compile (Nat → Snapshot → Locals → Runtime Unit) := do
  let some opening := opening | return fun _ _ _ => pure ()
  let mode ← read ctx opening.mode
  let name ← read ctx opening.name
  return fun key snapshot locals => do
    let kind ← mode snapshot locals
    discard <| openExternal key (← name snapshot locals) kind opening.name.origin true

/-- Capture the status target before evaluating the external name and mode. -/
private def openInstruction (read : CompileRead) (ctx : Context) (status : Option Expr)
    (file name mode : Expr) (site : Origin) : Compile Instruction := do
  let handle ← fileHandle ctx file
  let out ← status.mapM (variableTarget read ctx)
  let externalName ← read ctx name
  let kind ← read ctx mode
  return .store fun snapshot locals => do
    let write ← out.mapM (· snapshot locals)
    let result ← openExternal (← handle locals) (← externalName snapshot locals)
      (← kind snapshot locals) site write.isNone
    let locals ← flushLocals locals
    if let some set := write then return ← set result locals
    return locals

/-- READ on a file of unconstrained arrays reports the full length, even
when the destination accepts only an initial segment (IEEE 1076 §5.5.2). -/
private def readInstruction (compile : CompileOperand) (ctx : Context) (file dest : Expr)
    (length : Option Expr) (site : Origin) : Compile Instruction := do
  let handle ← fileHandle ctx file
  let design := ctx.kernel.design
  let .file sid := design.program.behavior.library.types[file.type.index]!.shape
    | errorAt site .invalidCore "READ requires a file"
  let subtype ← Concurrent.specialize design ctx.owner sid
  let target ← variableTarget (contents compile) ctx dest
  let size ← length.mapM (variableTarget (contents compile) ctx)
  let current ← if length.isSome then some <$> compile ctx dest else pure none
  return .store fun snapshot locals => do
    let write ← target snapshot locals
    let setSize ← size.mapM (· snapshot locals)
    let data ← FileIO.read (← handle locals) site
    checkValue ctx subtype site data
    if let (some count, some load) := (setSize, current) then
      let .array items := data | errorAt site .typeMismatch "expected an array file element"
      let .array old := (← load snapshot locals).value | errorAt site .typeMismatch "expected an array target"
      let value := Value.array (items.take old.length ++ old.drop items.length)
      return ← count (.number items.length) (← write value (← flushLocals locals))
    write data (← flushLocals locals)

/-- Compile the implicit operations by their resolved declaration, so user
overloads and the field-oriented TEXTIO procedures remain independent. -/
def fileProcedure (compile : CompileOperand) (ctx : Context) (name : String)
    (args : List Expr) (site : Origin) : Compile Instruction := do
  let read := contents compile
  match name, args with
  | "file_open", [f, n, k] => openInstruction read ctx none f n k site
  | "file_open", [s, f, n, k] => openInstruction read ctx (some s) f n k site
  | "read", f :: v :: more => readInstruction compile ctx f v more.head? site
  | "write", [file, value] =>
    let handle ← fileHandle ctx file
    let load ← read ctx value
    return .store fun snapshot locals => do
      FileIO.write (← handle locals) (← load snapshot locals) site
      flushLocals locals
  | "file_close", [file] | "flush", [file] =>
    let handle ← fileHandle ctx file
    return .store fun _ locals => do
      let key ← handle locals
      if name == "flush" then FileIO.flush key site
      else modify fun state => {state with storage.handles := state.storage.handles.erase key}
      return locals
  | _, _ => errorAt site .invalidCore "invalid file operation profile"

end LeanVHDL.Simulation.Compiler
