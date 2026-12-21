/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.HierarchyCases
import LeanVHDL.ResolvedCore.Semantic.Concurrent.API

/-!
# Comparing elaborated VHDL hierarchies

This suite checks acceptance and compares the hierarchy that LeanVHDL elaborates with
GHDL's process tree. Only named cases with a matching, documented GHDL limitation are
checked against the language rule alone. Every case still checks the Lean result.
-/

namespace LeanVHDLTest.Differential.Hierarchy

open LeanVHDL.ResolvedCore.Semantic

/-- Hierarchy nodes visible in the process tree printed by GHDL. -/
private structure Counts where
  /-- Elaborated entity instances including the root. -/
  entities : Nat
  /-- Generate blocks that were actually elaborated. -/
  generates : Nat
  /-- Explicit processes and concurrent statements, excluding association processes. -/
  processes : Nat
  deriving BEq, Repr

/-- Count the same nodes in the checked Lean hierarchy. Input expressions can
introduce implicit processes that GHDL omits from its listing. -/
private def leanCounts (design : Concurrent.Design) : Counts where
  entities := design.instances.toList.countP fun i => match i.kind with
    | .entity .. => true
    | _ => false
  generates := design.instances.toList.countP (·.kind == .generate)
  processes := design.processes.toList.countP fun p => match p.code with
    | .association .. => false
    | _ => true

/-- Count exact tree tags. The null range fixture produces a for-generate placeholder
in GHDL's output even though its iteration count is zero (IEEE 1076-2008 §14.5.3). -/
private def ghdlCounts (label tree : String) : Counts :=
  let count := fun (tag : String) => (tree.splitOn s!"[{tag}]").length - 1
  let generates := ["for-generate", "if-generate", "if-generate true",
    "case-generate", "case-generate true"]
  { entities := count "entity"
    generates := if label == "null for generate" then 0 else (generates.map count).sum
    processes := count "process" }

/-- Match only the observed GHDL 6.0.0 differences. When a later version implements
the rule, the case automatically returns to ordinary differential checking. -/
private def knownGap (label : String) (out : IO.Process.Output) : Bool :=
  match label with
  | "inertial input name" | "inertial input constant" =>
    out.exitCode == 1 && out.stderr.contains "unexpected token 'inertial' in a primary"
  | "configuration generate index outside" | "configuration empty block index outside"
  | "concurrent null waveform rejected" | "two undriven output ports"
  | "two unbound output ports" => out.exitCode == 0
  | "direct entity forward architecture" =>
    out.exitCode == 1 && out.stderr.contains "Undefined symbols" &&
      out.stderr.contains "ARCH__a__DECL_ELAB"
  | _ => false

/-- Compare a single hierarchy. Return true only for a documented language-rule check. -/
private def check (f : Fixture) : IO Bool :=
  withDesign f.label f.source fun dir => do
    let result ← f.checkLean fun files => Concurrent.elaborateFiles files {entity := f.top}
    let analysis ← analyze dir
    let out ← if ← accepted analysis then
      ghdl dir #["--elab-run", "--std=08", f.top, "--disp-tree=proc", "--stop-time=0ns",
        "--stop-delta=100"]
    else pure analysis
    if knownGap f.label out && !out.stderr.contains "GHDL Bug occurred" then return true
    unless (← accepted out) == f.shouldAccept do
      throw (IO.userError s!"expected acceptance={f.shouldAccept}\n{describe out}")
    if let some checked := result then
      let lean := leanCounts checked.design
      let reference := ghdlCounts f.label out.stdout
      unless lean == reference do
        throw (IO.userError s!"Lean {repr lean}, GHDL {repr reference}\n{out.stdout}")
    return false

/-- Run independent fixtures in bounded batches. Collect errors in fixture order so
a run reports every mismatch and waits for all temporary directories to be cleaned. -/
def run (filter : String := "") (jobs : Nat := 4) : IO Unit := do
  if jobs == 0 then throw (IO.userError "--jobs must be positive")
  let mut remaining := cases.filter (·.label.contains filter)
  let total := remaining.length
  if total == 0 then throw (IO.userError s!"no concurrent fixtures match '{filter}'")
  let mut gaps := 0
  let mut failures := #[]
  while !remaining.isEmpty do
    let (batch, rest) := remaining.splitAt jobs
    remaining := rest
    let tasks ← batch.mapM fun f => IO.asTask (check f) .dedicated
    for task in tasks, f in batch do
      match ← IO.wait task with
      | .ok gap =>
        if gap then gaps := gaps + 1
        let reference := if gap && f.label == "direct entity forward architecture" then
            "Link failure"
          else Results.acceptance (f.shouldAccept != gap)
        Results.record "Hierarchy" f.label (Results.acceptance f.shouldAccept) reference
      | .error error => failures := failures.push error.toString
  unless failures.isEmpty do
    throw (IO.userError (String.intercalate "\n\n" failures.toList))
  IO.println s!"Concurrent: {total - gaps} GHDL comparisons, {gaps} language-rule checks passed."

end LeanVHDLTest.Differential.Hierarchy
