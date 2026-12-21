/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Evaluate
import LeanVHDLTest.Differential.Ghdl

/-!
# Comparing numeric testbench messages

Each simulator must reach a completion marker and emit the same ordered
reports and assertions. Expected arithmetic errors stay in the comparison.
-/

namespace LeanVHDLTest.Differential

open LeanVHDL LeanVHDL.ResolvedCore

/-- Run one unchanged VHDL source in each simulator. The LLVM linker can
write host diagnostics, so elaboration and simulation run separately. -/
def checkNumericMessages (family label source : String) (rows : Nat) (expectErrors : Bool)
    (acceptedDifference : IO.Process.Output → Bool := fun _ => false) : IO Unit :=
    withDesign label source fun dir => do
  let file ← IO.ofExcept (SourceFile.ofText "fixture.vhdl" source)
  let trace ← IO.ofExcept (LeanVHDL.trace file.tree (limits := {maxStatements := 5000000}))
  let notes := trace.messages.filter (·.severity == .note)
  unless notes.size == rows && notes.back?.any (·.text == "completed") &&
      trace.hasErrors == expectErrors do
    throw (IO.userError s!"{label} unexpected simulation result {notes.size} reports")
  let analysis ← analyze dir
  if analysis.exitCode != 0 then
    if acceptedDifference analysis then
      Results.record family label "Completed" "Rejected"
      IO.println s!"Known difference in {label}. GHDL retains the hidden implicit homograph."
      return
    throw (IO.userError (describe analysis))
  discard (checkedGhdl dir #["-e", "--std=08", "bench"])
  let result ← checkedGhdl dir #["-r", "--std=08", "bench", "--assert-level=failure"]
  let output := (result.stdout ++ result.stderr).replace "\r\n" "\n"
  let lines := (output.splitOn "\n").filter (!·.isEmpty)
  unless lines.length == trace.messages.size do
    throw (IO.userError s!"{label} produced {trace.messages.size} messages, GHDL produced {lines.length}")
  for m in trace.messages, line in lines do
    let ns := m.instant.timeFs / 1000000
    let instant := if ns == 0 then "0ms" else s!"{ns}ns"
    let suffix := s!":@{instant}:({m.kind} {m.severity}): {m.text}"
    unless ns * 1000000 == m.instant.timeFs && line.endsWith suffix do
      throw (IO.userError s!"{label} LeanVHDL {suffix}, GHDL {line}")
  Results.matched family label "Completed" s!"{lines.length} messages"
  IO.println s!"{label} matched {lines.length} {family} messages."

end LeanVHDLTest.Differential
