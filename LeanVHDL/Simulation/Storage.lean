/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.TextIO.Codec

/-!
# Storage for access values, protected objects and files

Each run owns a heap and a collection of named external files. Allocation
returns an identity. Copying an access value preserves that identity, and
deallocation invalidates every alias. File cursors belong to file objects,
while the records belong to the external file across close and reopen.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Issue an identity beyond all static object slots and earlier allocations. -/
def freshAddress : Runtime Nat := do
  let address := (← get).storage.next
  modify fun state => {state with storage.next := address + 1}
  return address

/-- Allocate a designated variable, retaining the actual array bounds. -/
def allocate (operand : Operand) : Runtime Value := do
  let address ← freshAddress
  modify fun state => {state with storage.heap := state.storage.heap.insert address operand}
  return .pointer address

/-- Resolve an access value once. A dangling alias is diagnosed independently
of a null value, even if a new object has since been allocated. -/
def designated (value : Value) (site : Origin) : Runtime (Nat × Operand) := do
  let .pointer address := value | errorAt site .typeMismatch "dereference of a null access value"
  let some operand := (← get).storage.heap.get? address
    | errorAt site .invalidBinding "access to a deallocated object"
  return (address, operand)

/-- DEALLOCATE(null) is a no-op. The caller also sets the actual variable to null. -/
def deallocate (value : Value) (site : Origin) : Runtime Unit := do
  if value == .null_ then return
  let (address, _) ← designated value site
  modify fun state => {state with storage.heap := state.storage.heap.erase address}

/-- Read a LINE through the same heap used for other access-to-array types. -/
def TextIO.readLineValue (value : Value) (site : Origin) : Runtime String := do
  if value == .null_ then return ""
  let (_, operand) ← designated value site
  liftM <| TextIO.lineText operand.value site

/-- Construct a new LINE designating a STRING indexed from one. -/
def TextIO.newLine (text : String) : Runtime Value := do
  allocate {
    value := TextIO.characters text,
    indices := [{left := .number 1, direction := .to, right := .number text.length}]}

/-- Successful field operations replace and deallocate the previous LINE.
On a read, retain the suffix's original index direction and right bound. -/
def TextIO.replaceLine (old : Value) (text : String) (site : Origin) (suffix := false) :
    Runtime Value := do
  if old == .null_ then return ← newLine text
  let (_, previous) ← designated old site
  deallocate old site
  if suffix && !text.isEmpty then
    if let [bounds] := previous.indices then
      if let .number right := bounds.right then
        let distance : Rat := text.length - 1
        let left := if bounds.direction == .to then right - distance else right + distance
        return ← allocate {value := characters text, indices := [{bounds with left := .number left}]}
  newLine text

/-- Replace an external file without changing the order of existing names. -/
def Files.put (files : Files) (name : String) (data : Array Value) : Files :=
  if files.any (·.1 == name) then files.map fun f => if f.1 == name then (name, data) else f
  else files ++ [(name, data)]

/-- FILE_OPEN_STATUS positions are defined by STANDARD. On failure neither
the existing connection nor the external contents change. -/
def Storage.openFile (storage : Storage) (key : Nat) (name : String) (mode : Value) :
    Storage × Nat := Id.run do
  if storage.handles.contains key then return (storage, 1)
  let .enumeration kind := mode | return (storage, 3)
  if kind > 2 then return (storage, 3)
  if name == "STD_INPUT" || name == "STD_OUTPUT" then
    if (name == "STD_INPUT") != (kind == 0) then return (storage, 3)
    let handles := storage.handles.insert key {name, readable := kind == 0}
    return ({storage with handles}, 0)
  let existing := storage.files.lookup name
  if name.isEmpty || (kind == 0 && existing.isNone) then return (storage, 2)
  let files := if kind == 1 || existing.isNone then storage.files.put name #[] else storage.files
  let handles := storage.handles.insert key {name, readable := kind == 0}
  return ({storage with files, handles}, 0)

namespace FileIO

/-- The two predefined TEXTIO files occupy slots before elaborated objects. -/
def input : Nat := 0

/-- The standard output sink is shared by WRITELINE, TEE and WRITE. -/
def output : Nat := 1

/-- Demand an open file before inspecting its mode or cursor. -/
private def connection (key : Nat) (site : Origin) : Runtime FileHandle := do
  let some file := (← get).storage.handles.get? key | errorAt site .invalidBinding "file is closed"
  return file

/-- ENDFILE is true for every open write-only object. -/
def atEnd (key : Nat) (site : Origin) : Runtime Bool := do
  let handle ← connection key site
  if !handle.readable then return true
  let storage := (← get).storage
  if handle.name == "STD_INPUT" then return storage.remaining.isEmpty
  return handle.cursor >= ((storage.files.lookup handle.name).getD #[]).size

/-- Read exactly one element and advance just this object's cursor. -/
def read (key : Nat) (site : Origin) : Runtime Value := do
  let file ← connection key site
  unless file.readable do errorAt site .invalidBinding "READ requires READ_MODE"
  let storage := (← get).storage
  if file.name == "STD_INPUT" then
    let record :: tail := storage.remaining | errorAt site .invalidLiteral "READLINE at end of STD.TEXTIO.INPUT"
    if record.toList.any (fun c => c.toNat > 255 || c == '\n' || c == '\r') then
      errorAt site .invalidLiteral "expected one record of VHDL CHARACTER values"
    modify fun state => {state with storage.remaining := tail}
    return TextIO.characters record
  let some value := (storage.files.lookup file.name).bind (·[file.cursor]?)
    | errorAt site .invalidLiteral "READ at end of file"
  let handles := storage.handles.insert key {file with cursor := file.cursor + 1}
  modify fun state => {state with storage.handles := handles}
  return value

/-- Writes commit immediately. FLUSH only needs to check access mode. -/
def flush (key : Nat) (site : Origin) : Runtime Unit := do
  if (← connection key site).readable then errorAt site .invalidBinding "file is read-only"

/-- Append a complete element, including an empty TEXT record. -/
def write (key : Nat) (value : Value) (site : Origin) : Runtime Unit := do
  flush key site
  let storage := (← get).storage
  let name := (← connection key site).name
  if name == "STD_OUTPUT" then
    let text ← TextIO.lineText value site
    modify fun state => {state with storage.written := storage.written.push text}
  else
    let records := (storage.files.lookup name).getD #[]
    modify fun state => {state with storage.files := storage.files.put name (records.push value)}

end FileIO

end LeanVHDL.Simulation
