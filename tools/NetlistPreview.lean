/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.Examples.LeanFiles.DelayLine
import LeanVHDLTest.Examples.LeanFiles.HalfAdder
import LeanVHDLTest.Examples.LeanFiles.Latch
import LeanVHDLTest.Examples.LeanFiles.FullAdder

/-!
# Browser fixtures for the Infoview schematic

The browser test runs the real React viewer with the same per-instance
payloads as the Lean server. A small host stands in for editor navigation
and records save requests without writing files from the browser.
-/

open LeanVHDL LeanVHDL.Widgets LeanVHDL.Widgets.Netlist LeanVHDLTest.Examples
open Lean (toJson Json)

/-- Supply deterministic document positions and both views of each instance. -/
private def preview (source : VHDLFrontEnd.CST.Tree) (top : String)
    (imports : List VHDLFrontEnd.CST.Tree := []) : IO Json := do
  let diagram ← IO.ofExcept (netlist source (some top) imports)
  let documents := (imports ++ [source]).toArray.mapIdx fun i tree =>
    some (SourceDocument.ofTree tree s!"file:///source{i}.lean" ⟨0,0⟩)
  let session : Session := {diagram, documents}
  let render := fun sheets => (sheets : Array CircuitIR.Netlist.Schematic.Sheet).map session.view
  let stats := diagram.stats
  return Json.mkObj [
    ("entries", toJson session.entries),
    ("stats", Json.mkObj [("original", toJson stats.original), ("retained", toJson stats.retained),
      ("protectedGates", toJson stats.protectedGates)]),
    ("original", toJson (render diagram.original.reverse)),
    ("optimized", toJson (render diagram.optimized.reverse))]

/-- Emit an external script so XML inside the test data is never parsed as HTML. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the output script path")
  let examples ← pure (Json.mkObj [
    ("delay", ← preview DelayLine.source "taps"),
    ("half", ← preview HalfAdder.source "half_adder"),
    ("latch", ← preview Latch.latch "d_latch"),
    ("full", ← preview FullAdder.source "full_adder" [HalfAdder.source])])
  IO.FS.writeFile path (Netlist.viewerCore ++ "\nwindow.examples = " ++ examples.compress ++ "\n")
