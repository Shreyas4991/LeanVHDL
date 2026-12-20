/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Tests.Concurrent

/-!
# Hierarchy comparison driver

The `concurrent_tests` executable runs the hierarchy tests. Its `--check` mode elaborates a
selected top from named files and prints acceptance and counts of entities, generate
instances and visible processes for comparison with GHDL.
-/

/-- Standalone entry point for the Concurrent tests. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then LeanVHDL.ResolvedCore.ConcurrentTests.run
  else if args.head? == some "--check" then
    let top := args[1]?.getD "t"
    let mut files := []
    let mut parsed := true
    for path in args.drop 2 do
      match LeanVHDL.VHDLFrontEnd.parse .design (← IO.FS.readFile path) with
      | .ok tree => files := files ++ [{name := path,tree : LeanVHDL.ResolvedCore.SourceFile}]
      | .error _ => parsed := false
    let result := if parsed then LeanVHDL.ResolvedCore.Semantic.Concurrent.elaborateFiles files {entity := top} else .error []
    match result with
    | .ok result =>
      IO.println "accept"
      let entities := result.design.instances.toList.filter (fun i => match i.kind with | .entity .. => true | _ => false)
      let generates := result.design.instances.toList.filter (fun i => i.kind == .generate)
      let visibleProcesses := result.design.processes.toList.filter (fun p => match p.code with | .association .. => false | _ => true)
      IO.println s!"entities={entities.length} generates={generates.length} processes={visibleProcesses.length}"
    | .error errors => IO.println "reject"; IO.eprintln (reprStr errors)
  else throw (IO.userError "usage: concurrent_tests [--check TOP FILE ...]")
