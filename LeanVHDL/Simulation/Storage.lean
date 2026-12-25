/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Basic
import LeanVHDL.Standard.TextFields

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

namespace TextIO

export TextFields (characters lineText readLogic truncatedField? parseField justify formatField)

end TextIO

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

/-- Replace the contents of a named file without reordering other names. -/
def Files.put (files : Files) (name : String) (data : Array Value) : Files :=
  FileInputs.Records.put files name data

/-- Open a connection while preserving local variables and protected state. -/
def Storage.openFile (storage : Storage) (key : Nat) (name : String) (mode : Value) :
    Storage × Nat :=
  let (files, status) := storage.toFileStore.openFile key name mode
  ({storage with toFileStore := files}, status)

namespace FileIO

/-- The two predefined TEXTIO files occupy slots before elaborated objects. -/
def input : Nat := 0

/-- The standard output sink is shared by WRITELINE, TEE and WRITE. -/
def output : Nat := 1

/-- Apply the common file semantics without changing the rest of the activation. -/
def transfer (operation : FileStore.Transfer α) : Runtime α := do
  let (value, files) ← operation.run (← get).storage.toFileStore
  modify fun state => {state with storage.toFileStore := files}
  return value

/-- Test the cursor without consuming a record. -/
def atEnd (key : Nat) (site : Origin) : Runtime Bool :=
  transfer (FileStore.atEnd key site)

/-- Read and advance the selected connection. -/
def read (key : Nat) (site : Origin) : Runtime Value :=
  transfer (FileStore.read key site)

/-- Verify that pending writes can be flushed. -/
def flush (key : Nat) (site : Origin) : Runtime Unit :=
  transfer (FileStore.flush key site)

/-- Append one record through a writable connection. -/
def write (key : Nat) (value : Value) (site : Origin) : Runtime Unit :=
  transfer (FileStore.write key value site)

end FileIO

end LeanVHDL.Simulation
