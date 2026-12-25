/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Standard.ScalarText
import Std.Data.TreeMap

/-!
# VHDL file connections and external records

An external name identifies a sequence of values. Opening that name creates
a connection with its own cursor. Both the elaborator and the simulator use
these operations so a read in an initializer advances the same cursor seen
by the first process. External names never access the host filesystem.
-/

namespace LeanVHDL.ResolvedCore.Semantic

/-- Records in transfer order. Each TEXT record is a STRING without its separator. -/
abbrev FileInputs.Records := List (String × Array Value)

/-- Inputs supplied before elaboration when a declaration can do file I/O. -/
structure FileInputs where
  /-- Initial contents keyed by the external name. -/
  files : FileInputs.Records := []
  /-- Records of STD.TEXTIO.INPUT in transfer order. -/
  inputLines : List String := []
  deriving Repr, BEq, Inhabited

/-- An open file object has its own cursor into an external sequence. -/
structure FileHandle where
  /-- External name resolved at the most recent successful open. -/
  name : String
  /-- READ_MODE is the sole readable mode. WRITE and APPEND both append records. -/
  readable : Bool
  /-- Zero-based offset of the next record to read. -/
  cursor : Nat := 0
  deriving Repr, Inhabited

/-- File state at a point in elaboration or simulation. Handles 0 and
1 belong to INPUT and OUTPUT. Other keys identify elaborated or local objects. -/
structure FileStore where
  /-- Open file objects, distinct from their external contents. -/
  handles : Std.TreeMap Nat FileHandle := {}
  /-- External contents persist across close and reopen. -/
  files : FileInputs.Records := []
  /-- Input records that READLINE has yet to consume. -/
  remaining : List String := []
  /-- Complete records in the order WRITELINE committed them. -/
  written : Array String := #[]
  deriving Repr, Inhabited

/-- Create the two standard connections and load the supplied records. -/
def FileStore.start (inputs : FileInputs) : FileStore :=
  {files := inputs.files, remaining := inputs.inputLines
   handles := (Std.TreeMap.empty.insert 0 {name := "STD_INPUT", readable := true}).insert
     1 {name := "STD_OUTPUT", readable := false}}

/-- Replace an external file without changing the order of existing names. -/
def FileInputs.Records.put (files : FileInputs.Records) (name : String) (data : Array Value) : FileInputs.Records :=
  if files.any (·.1 == name) then files.map fun f => if f.1 == name then (name, data) else f
  else files ++ [(name, data)]

/-- FILE_OPEN_STATUS positions are defined by STANDARD. On failure neither
the existing connection nor the external contents change. -/
def FileStore.openFile (storage : FileStore) (key : Nat) (name : String) (mode : Value) :
    FileStore × Nat := Id.run do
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

namespace FileStore

/-- Operations preserve the calling interpreter's diagnostics and source positions. -/
abbrev Transfer := StateT FileStore Result

/-- The status overload reports errors to the caller. The shorter profile
raises a diagnostic at the same failing FILE_OPEN operation. -/
def connect (key : Nat) (name mode : Value) (site : Origin) (checked : Bool) :
    Transfer Value := do
  let some name := ScalarText.decode name | errorAt site .typeMismatch "expected a file name"
  let (store, status) := (← get).openFile key name mode
  if checked && status != 0 then
    let reason := (["OPEN_OK", "STATUS_ERROR", "NAME_ERROR", "MODE_ERROR"][status]?).getD "invalid status"
    errorAt site .invalidBinding s!"FILE_OPEN {reason} for '{name}'"
  set store
  return .enumeration status

/-- Demand an open file before inspecting its mode or cursor. -/
private def connection (key : Nat) (site : Origin) : Transfer FileHandle := do
  let some file := (← get).handles.get? key | errorAt site .invalidBinding "file is closed"
  return file

/-- ENDFILE is true for every open write-only object. -/
def atEnd (key : Nat) (site : Origin) : Transfer Bool := do
  let handle ← connection key site
  if !handle.readable then return true
  let storage ← get
  if handle.name == "STD_INPUT" then return storage.remaining.isEmpty
  return handle.cursor >= ((storage.files.lookup handle.name).getD #[]).size

/-- Read exactly one element and advance just this object's cursor. -/
def read (key : Nat) (site : Origin) : Transfer Value := do
  let file ← connection key site
  unless file.readable do errorAt site .invalidBinding "READ requires READ_MODE"
  let storage ← get
  if file.name == "STD_INPUT" then
    let record :: tail := storage.remaining | errorAt site .invalidLiteral "READLINE at end of STD.TEXTIO.INPUT"
    if record.toList.any (fun c => c.toNat > 255 || c == '\n' || c == '\r') then
      errorAt site .invalidLiteral "expected one record of VHDL CHARACTER values"
    modify fun state => {state with remaining := tail}
    return ScalarText.encode record
  let some value := (storage.files.lookup file.name).bind (·[file.cursor]?)
    | errorAt site .invalidLiteral "READ at end of file"
  let handles := storage.handles.insert key {file with cursor := file.cursor + 1}
  modify fun state => {state with handles := handles}
  return value

/-- Writes commit immediately. FLUSH only needs to check access mode. -/
def flush (key : Nat) (site : Origin) : Transfer Unit := do
  if (← connection key site).readable then errorAt site .invalidBinding "file is read-only"

/-- Append a complete element, including an empty TEXT record. -/
def write (key : Nat) (value : Value) (site : Origin) : Transfer Unit := do
  flush key site
  let storage ← get
  let name := (← connection key site).name
  if name == "STD_OUTPUT" then
    let some text := ScalarText.decode value | errorAt site .typeMismatch "expected a TEXT record"
    modify fun state => {state with written := storage.written.push text}
  else
    let records := (storage.files.lookup name).getD #[]
    modify fun state => {state with files := storage.files.put name (records.push value)}

/-- Transfer a whole TEXT record. READLINE replaces the buffer with the
input. WRITELINE and TEE return an empty buffer. TEE on OUTPUT itself
appends twice to the same record before writing the two line endings. -/
def transferLine (name : String) (key : Nat) (text : String) (limit : Nat)
    (origin : Origin) : Transfer String := do
  let input := name == "readline"
  let record ← if input then do
      let some result := ScalarText.decode (← read key origin)
        | errorAt origin .typeMismatch "expected a TEXT record"
      pure result
    else pure text
  let doubled := name == "tee" && key == 1
  if record.length * (if doubled then 2 else 1) > limit then
    errorAt origin .invalidLiteral "TEXTIO line length limit exceeded"
  if input then return record
  write key (ScalarText.encode (if doubled then record ++ record else record)) origin
  if name == "tee" then write 1 (ScalarText.encode (if doubled then "" else record)) origin
  return ""

end FileStore

end LeanVHDL.ResolvedCore.Semantic
