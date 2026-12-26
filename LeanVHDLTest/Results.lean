/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import Lean.Data.Json

/-!
# Machine-readable test results

Test drivers collect verified observations in execution order. Only the driver thread
records results, including the results of parallel hierarchy checks. A failed or filtered
run leaves the last complete report intact. The optional documentation tool consumes
the JSON without having to interpret human-readable log messages.
-/

namespace LeanVHDLTest.Results

/-- One tested input or named sweep. The reference result is empty for native suites. -/
private structure Row where
  /-- Name of the test set. -/
  suite : String
  /-- Fixture identifier within the set. -/
  test : String
  /-- Observed LeanVHDL outcome. -/
  lean : String
  /-- Observed GHDL outcome, when compared. -/
  ghdl : String
  /-- Measurement details or expected diagnostics. -/
  notes : String
  deriving Lean.ToJson

/-- Collection is active only during an explicitly scoped driver run. -/
private initialize pending : IO.Ref (Option (Array Row)) ← IO.mkRef none

/-- Record the two observations after checking the fixture's postconditions. -/
def record (suite test lean : String) (ghdl notes : String := "") : IO Unit :=
  pending.modify (·.map (·.push ⟨suite, test, lean, ghdl, notes⟩))

/-- Record a successful equality check, including expected errors and rejections. -/
def matched (suite test result : String) (notes : String := "") : IO Unit :=
  record suite test result result notes

/-- Describe analysis results independently of whether rejection was expected. -/
def acceptance (accepted : Bool) : String :=
  if accepted then "Accepted" else "Rejected"

/-- Replace a completed report atomically. Each driver defines its own row schema. -/
def save (name : String) (compiler rows : Lean.Json) : IO Unit := do
  let data := Lean.Json.mkObj [("compiler", compiler), ("rows", rows)]
  let dir : System.FilePath := ".lake/test-results"
  IO.FS.createDirAll dir
  let file := dir / (name ++ ".json")
  IO.FS.writeFile (file.addExtension "tmp") (data.pretty ++ "\n")
  IO.FS.rename (file.addExtension "tmp") file

/-- Publish one complete JSON snapshot under the Lake build directory. -/
def collect (name compiler : String) (run : IO Unit) : IO Unit := do
  pending.set (some #[])
  try
    run
    let rows := (← pending.get).getD #[]
    if rows.isEmpty then throw (IO.userError s!"no test results collected for {name}")
    save name (.str compiler) (Lean.toJson rows)
  finally
    pending.set none

end LeanVHDLTest.Results
