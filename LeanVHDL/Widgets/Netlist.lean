/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Evaluate
import LeanVHDL.Widgets.Netlist.Session
import LeanVHDL.Widgets.Netlist.Viewer

/-!
# Inspecting synthesized circuits in Infoview

`#netlist_vhdl` draws the checked logic of a design. The original and
optimized views use the same elaborated circuit, so selecting an instance
or toggling optimization never runs the VHDL frontend again. Headless Lean
prints the selected equations and pin numbers.
-/

namespace LeanVHDL.Widgets.Netlist

open Lean Lean.Server CircuitIR.Netlist

/-- Only the module list and summary counts are needed to open the viewer. -/
structure Props where
  /-- All retained instances, with the top first. -/
  entries : Array Entry
  /-- Original, surviving and protected equation counts. -/
  stats : Json
  /-- Initially selected version of the circuit. -/
  optimized : Bool
  /-- Reference to the server's diagram and source maps. -/
  source : WithRpcRef Session
  deriving RpcEncodable

/-- Interactive schematic with source navigation and full-sheet export. -/
@[widget_module]
def schematic : ProofWidgets.Component Props where
  javascript := viewerScript

/-- Capture the compiled diagram once and attach the terminal alternative. -/
private def display (session : Session) (optimized : Bool) : CoreM Unit := do
  let counts := session.diagram.stats
  let stats := Json.mkObj [("original", toJson counts.original), ("retained", toJson counts.retained),
    ("protectedGates", toJson counts.protectedGates)]
  let props : Props := {entries := session.entries, stats, optimized, source := ← WithRpcRef.mk session}
  let widget ← Widget.WidgetInstance.ofHash schematic.javascriptHash (rpcEncode props)
  logInfo (.ofWidget widget (toMessageData (session.diagram.toText optimized)))

/-- Resolve all design locations in the same order used for semantic analysis. -/
def showNetlist (source : VHDLFrontEnd.CST.Tree) (ref : Option SourceReference)
    (top : Option String) (imports : List (VHDLFrontEnd.CST.Tree × Option SourceReference))
    (genericMap : Option String) (hierarchical optimized : Bool) (encoding : StateEncoding)
    (flatten dontTouch : List String) : CoreM Unit := do
  let result := LeanVHDL.netlist source top (imports.map Prod.fst) genericMap hierarchical
    encoding flatten dontTouch
  let diagram ← match result with
    | .ok value => pure value
    | .error message => throwError "{message}"
  let docs ← (imports ++ [(source,ref)]).mapM fun (tree,loc) => SourceDocument.resolve tree loc
  display {diagram, documents := docs.toArray} optimized

end LeanVHDL.Widgets.Netlist

namespace LeanVHDL

/-- `#netlist_vhdl dut` displays an interactive schematic in Infoview.
Select a gate or wire to inspect it, trace its fan-in or fan-out, or jump
to the source. Double-click a child to open it. Drag to pan and scroll to
zoom. Save SVG writes the complete selected module beside this Lean file.

Use `(top := "adder")`, `(imports := [cells])` and `(genericMap := "n => 4")`
as for `#synth_vhdl`. Hierarchy is visible by default. Use `(hierarchical :=
false)` for flat logic, or `(flatten := ["first"])` to inline one instance.
`(dontTouch := ["u_delay"])` preserves a subtree. `(encoding := .oneHot)`
selects one-hot state. `(optimize := true)` opens the optimized view.
Switch between versions in the toolbar. KEEP marks protected structure.

Use `LeanVHDL.netlist` to work directly with the graph in Lean. -/
syntax (name := netlistVhdl) "#netlist_vhdl " term:max (ppSpace vhdlSynthOption)* : command

macro_rules
  | `(#netlist_vhdl $source:term $[$args:vhdlSynthOption]*) => do
    let mut top ← `(none)
    let mut imports ← `([])
    let mut genericMap ← `(none)
    let mut dontTouch ← `([])
    let mut flatten ← `([])
    let mut hierarchical ← `(true)
    let mut encoding ← `(LeanVHDL.CircuitIR.Netlist.StateEncoding.binary)
    let mut optimize ← `(false)
    let mut seen := []
    for arg in args do
      let key := arg.raw[1].getAtomVal
      if seen.contains key then Lean.Macro.throwErrorAt arg s!"duplicate option '{key}'"
      seen := key :: seen
      match arg with
      | `(vhdlSynthOption| (top := $name:str)) => top ← `(some $name)
      | `(vhdlSynthOption| (imports := [$trees:term,*])) =>
        let entries ← trees.getElems.mapM fun tree => `(($tree, vhdlLocation% $tree))
        imports ← `([$entries,*])
      | `(vhdlSynthOption| (imports := $trees:term)) =>
        imports ← `(List.map (fun tree => (tree, none)) $trees)
      | `(vhdlSynthOption| (genericMap := $map:str)) => genericMap ← `(some $map)
      | `(vhdlSynthOption| (output := $_:str)) =>
        Lean.Macro.throwErrorAt arg "use Save SVG in the viewer or #synth_vhdl for Verilog output"
      | `(vhdlSynthOption| (dontTouch := $paths:term)) => dontTouch := paths
      | `(vhdlSynthOption| (flatten := $paths:term)) => flatten := paths
      | `(vhdlSynthOption| (hierarchical := $flag:term)) => hierarchical := flag
      | `(vhdlSynthOption| (encoding := $mode:term)) => encoding := mode
      | `(vhdlSynthOption| (optimize := $flag:term)) => optimize := flag
      | _ => Lean.Macro.throwUnsupported
    `(#eval LeanVHDL.Widgets.Netlist.showNetlist $source (vhdlLocation% $source)
      $top $imports $genericMap $hierarchical $optimize $encoding $flatten $dontTouch)

end LeanVHDL
