/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.CircuitIR.Synthesis
import LeanVHDLTest.CircuitIR.Resolved
import LeanVHDLTest.Examples.LeanFiles.FullAdder
import LeanVHDLTest.Examples.LeanFiles.Latch

/-!
# Schematic extraction, source links and SVG regression tests

These checks exercise both versions of a diagram without running a browser.
They verify terminal identities, hierarchy, retained delay stages, storage
controls, imported locations and safe creation of standalone drawings.
-/

namespace LeanVHDLTest.SchematicTests

open LeanVHDL CircuitIR.Netlist.Schematic Widgets Widgets.Netlist Synthesis

/-- Fail at the first incorrect observation. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Find a retained instance in one version of a diagram. -/
private def sheet (sheets : Array Sheet) (path : String) : IO Sheet := do
  let some item := sheets.find? (·.path == path)
    | throw (IO.userError s!"missing schematic for {path}")
  return item

/-- Verify a unique driver for each consumer and a route for each connection. -/
private def connections (item : Sheet) : IO Unit := do
  let drawing := layout item
  ensure (drawing.routes.size == item.wires.size && drawing.boxes.size == item.nodes.size)
    s!"incomplete layout of {item.path}"
  let mut seen : Std.HashSet (Nat × Nat) := {}
  for edge in item.wires do
    let a := item.nodes[edge.driver]!.outputs[edge.output]!
    let b := item.nodes[edge.sink]!.inputs[edge.input]!
    ensure (a.wire == b.wire && !seen.contains (edge.sink,edge.input))
      s!"misconnected {item.path} wire {b.wire}"
    seen := seen.insert (edge.sink,edge.input)
  ensure (seen.size == (item.nodes.toList.map (·.inputs.size)).sum) "undriven pin"

/-- The marked pair retains both primitives when its identical sibling simplifies. -/
private def preservation : IO Unit := do
  let diagram ← IO.ofExcept (netlist Examples.DelayLine.source (some "taps"))
  let original ← sheet diagram.original "taps"
  let top ← sheet diagram.optimized "taps"
  ensure (original.nodes.any (·.change == .removed) && !top.nodes.any (·.change == .removed))
    "dead logic comparison lost"
  let line ← sheet diagram.optimized "taps.u_line"
  let pair ← sheet diagram.optimized "taps.u_pair"
  let plain ← sheet diagram.optimized "taps.u_plain"
  ensure (line.kept && line.nodes.all (·.kept) && line.nodes.any (·.symbol == .buffer))
    "missing protected buffer"
  ensure ((pair.nodes.filter (·.symbol == .inverter)).size == 2 &&
      !plain.nodes.any (·.symbol == .inverter)) "wrong inverter count"
  ensure ((renderSvg top).contains "IN u_line.d · taps.x[0]") "missing actual on port tooltip"
  let .error reason := netlist Examples.DelayLine.source (some "taps") (flatten := ["u_line"])
    | throw (IO.userError "inlined protected instance")
  ensure (reason.contains "protected") reason

/-- Exercise module boundaries, hidden package links, feedback and arithmetic. -/
private def circuits : IO Unit := do
  for f in [registerPair, bridge, tiles, bank, pipeline, wide, counter] do
    let diagram ← IO.ofExcept (netlist f.source (some f.name))
    for item in diagram.original ++ diagram.optimized do connections item
    let top ← sheet diagram.optimized f.name
    if f.name == bank.name then
      ensure (top.nodes.any (·.symbol == .memory)) "RAM was split up"
    if f.name == wide.name then
      ensure (top.nodes.any (·.symbol == .arithmetic)) "missing word arithmetic"
    if f.name == pipeline.name then
      let roles := (top.nodes.filter (·.symbol == .register)).toList.flatMap (·.inputs.toList)
      ensure (roles.any (·.label == "CLK↓") && roles.any (·.label == "CLK↑") &&
        roles.any (·.label == "/RST=0")) "missing clock or reset polarity"
  let latch ← IO.ofExcept (netlist Examples.Latch.latch)
  let top ← sheet latch.optimized "d_latch"
  ensure (top.nodes.any fun n => n.symbol == .latch && n.inputs.any (·.label == "EN"))
    "latch lost its enable"

/-- Two instances share a declaration in one imported source file. -/
private def imported : IO Unit := do
  let child := Examples.HalfAdder.source
  let parent := Examples.FullAdder.source
  let diagram ← IO.ofExcept (netlist parent (imports := [child]))
  let docs := #[some (SourceDocument.ofTree child "file:///child.lean" ⟨7,0⟩),
    some (SourceDocument.ofTree parent "file:///parent.lean" ⟨0,0⟩)]
  let session : Session := {diagram, documents := docs}
  let top ← sheet diagram.original "full_adder"
  ensure (top.id == diagram.root && top.parent.isNone) "invalid root"
  for name in ["first","second"] do
    let item ← sheet diagram.original ("full_adder." ++ name)
    ensure (item.parent == some top.id && top.nodes.any (·.child == some item.id)) "missing child"
    let view := session.view item
    let some gate := view.nodes.find? (·.title == "XOR") | throw (IO.userError "missing XOR")
    ensure (gate.location.any (·.uri == "file:///child.lean")) "wrong imported gate source"
    let .ok copy := Lean.fromJson? (α := Widgets.Netlist.View) (Lean.toJson view)
      | throw (IO.userError "widget JSON did not round-trip")
    ensure (copy.svg == view.svg) "widget JSON changed the schematic"
  let flat ← IO.ofExcept (netlist parent (imports := [child]) (hierarchical := false))
  ensure (flat.original.size == 1) "flat schematic still has hierarchy"
  let root ← sheet flat.original "full_adder"
  let some port := (session.view root).nodes.find? (·.title == "sum")
    | throw (IO.userError "missing output")
  ensure (port.location.any (·.uri == "file:///parent.lean")) "wrong flat output location"

/-- Unconnected crossings bridge in either direction. A shared trunk
gets a dot at a branch and stays straight at a plain bend. -/
private def wireCrossings : IO Unit := do
  let routes : Array Crossings.Route := #[
    ⟨0,[(20,10),(20,80)]⟩, ⟨0,[(20,10),(20,50),(5,50)]⟩,
    ⟨1,[(40,80),(40,10)]⟩, ⟨2,[(5,30),(60,30)]⟩,
    ⟨3,[(60,60),(5,60)]⟩, ⟨4,[(70,40),(80,40),(80,70)]⟩]
  let (paths,dots) := Crossings.render routes
  ensure (dots == [(20,50)]) "expected just the shared-net junction"
  ensure (paths[3]!.contains "H16 A4 4 0 0 1 24 30 H36 A4 4 0 0 1 44 30")
    "missing or duplicated bridges over shared tracks"
  ensure (paths[4]!.contains "H44 A4 4 0 0 0 36 60 H24 A4 4 0 0 0 16 60")
    "incorrect order or sweep of returning bridges"
  ensure (paths[0]!.contains "V23 M20 29" && paths[2]!.contains "V59 M40 53")
    "vertical strokes intersect the bridge crests"
  ensure (!paths[5]!.contains " A") "bend mistaken for a crossing"

/-- Markup in extended names stays text. Saving is explicit and exclusive. -/
private def exportDrawing : IO Unit := do
  let diagram ← IO.ofExcept (netlist Examples.HalfAdder.source)
  let top ← sheet diagram.original "half_adder"
  let item := {top with path := "<script>&"}
  let svg := renderSvg item
  let drawing := layout top
  ensure (svg.contains " A4 4 " && drawing.junctions.length == 2)
    "half adder must distinguish crossings from its two connected branches"
  for node in top.nodes, box in drawing.boxes do
    if node.symbol matches .binary _ then
      ensure (terminalY box node.outputs.size 0 == box.y + box.height / 2)
        "binary gate output must align with its symbol"
  ensure (svg.contains "&lt;script&gt;&amp;" && !svg.contains "<script>") "unsafe SVG markup"
  IO.FS.withTempDir fun dir => do
    let path ← saveSvg item dir "half_adder"
    ensure ((← IO.FS.readFile path) == svg ++ "\n") "exported SVG changed the diagram"
    for stem in ["half_adder", "../escape", ""] do
      let .error _ ← (saveSvg item dir stem).toBaseIO
        | throw (IO.userError "overwritten or unsafe SVG path")
      pure ()

/-- The hierarchy preserves both directions of each bidirectional pin.
There are four resolution points regardless of how the sheets are grouped. -/
private def sharedBus : IO Unit := do
  let source ← ResolvedTests.pair
  for hierarchy in [true,false] do
    let d ← IO.ofExcept (netlist source (some "pair") (hierarchical := hierarchy))
    for sheets in [d.original,d.optimized] do
      for item in sheets do connections item
      let top ← sheet sheets "pair"
      let buses := top.nodes.filter (·.symbol == .resolve)
      ensure (buses.size == 4 && buses.all (·.inputs.size == 2)) "lost a bus driver"
      ensure ((renderSvg top).contains "RESOLVE") "missing resolution symbol"
      if hierarchy then
        ensure (sheets.size == 3) "missing child sheet"
        for label in ["left_side","right_side"] do
          let child ← sheet sheets ("pair." ++ label)
          ensure (child.parent == some d.root && top.nodes.any (·.child == some child.id))
            "missing hierarchy link"
          let ports := renderSvg child
          ensure (ports.contains "pins__drive[3]" && ports.contains "pins__read[0]")
            "missing drive or readback tooltip"
      else ensure (sheets.size == 1) "flat diagram retained an unprotected child"
  let pad ← IO.ofExcept (netlist ResolvedTests.sharedPad)
  let root ← sheet pad.original "shared_pad"
  connections root
  ensure (root.nodes.any fun n => n.symbol == .resolve && n.inputs.size == 3)
    "external contribution missing from pad"

/-- Run the graph, editor and filesystem checks inside the native netlist suite. -/
def run : IO Unit := do
  preservation
  circuits
  imported
  wireCrossings
  sharedBus
  exportDrawing
  IO.println "Schematic tests passed for both views, source navigation and SVG export."

end LeanVHDLTest.SchematicTests
