/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Widgets.Netlist.Layout

/-!
# SVG for gates, ports, memories and module instances

The editor and standalone export use the same drawing. Only the editor
adds transient selection and navigation. All VHDL text is escaped before
insertion into SVG. Colors have light defaults for standalone documents
and inherit theme variables in the Infoview.
-/

namespace LeanVHDL.Widgets.Netlist

open CircuitIR.Netlist.Schematic

/-- User identifiers can contain XML delimiters in extended VHDL names. -/
private def escape (value : String) : String :=
  ((value.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"

/-- Avoid covering a neighboring terminal with a long name. The tooltip
and inspector both retain the complete spelling. -/
private def clip (s : String) (limit : Nat) : String :=
  if s.length ≤ limit then s else (s.take (limit - 1)).toString ++ "…"

/-- A text label in symbol-relative coordinates. -/
private def label (x y : Nat) (s : String) (size := 13) (anchor := "middle") : String :=
  s!"<text x='{x}' y='{y}' text-anchor='{anchor}' font-size='{size}' stroke='none' fill='currentColor'>{escape s}</text>"

/-- A single stroked path with no fill. -/
private def line (d : String) : String := s!"<path d='{d}' fill='none'/>"

/-- Background fill masks any wires behind the symbol. -/
private def shape (d : String) : String := s!"<path d='{d}'/>"

/-- A polarity bubble at the output of a negated primitive. -/
private def bubble : String := "<circle cx='105' cy='0' r='4'/>"

/-- Conventional curved OR and XOR outlines and a flat-back AND. -/
private def binaryGlyph (op : CircuitIR.Netlist.Binary) : String :=
  let inverted := op matches .nand | .nor | .xnor | .eq
  let xorGate := op matches .xor | .xnor | .eq | .ne
  let stem := if inverted then 109 else 101
  let body := if op matches .and | .nand then
      shape "M43 -21 H80 A21 21 0 0 1 80 21 H43 Z"
    else shape "M42 -21 Q83 -23 101 0 Q83 23 42 21 Q55 0 42 -21 Z"
  line s!"M0 -9 H55 M0 9 H55 M{stem} 0 H144" ++ body ++
    (if xorGate then line "M35 -21 Q48 0 35 21" else "") ++
    (if inverted then bubble else "")

/-- Symbols with a fixed shape are drawn around the vertical midpoint. -/
private def primitive (node : Node) : String :=
  match node.symbol with
  | .input => shape "M7 -16 H115 L132 0 L115 16 H7 Z" ++ line "M132 0 H144" ++
      label 64 5 (clip node.title 13)
  | .output => shape "M12 0 L29 -16 H137 V16 H29 Z" ++ line "M0 0 H12" ++
      label 80 5 (clip node.title 13)
  | .literal => "<circle cx='72' cy='0' r='15'/>" ++ line "M87 0 H144" ++ label 72 5 node.title
  | .buffer | .inverter =>
    let inv := node.symbol == .inverter
    shape "M49 -21 L101 0 L49 21 Z" ++ line "M0 0 H49" ++
      (if inv then bubble ++ line "M109 0 H144" else line "M101 0 H144")
  | .binary op => binaryGlyph op
  | .mux => shape "M45 -29 L99 -17 V17 L45 29 Z" ++
      line "M0 -18 H45 M0 0 H45 M0 18 H45 M99 0 H144" ++
      "<g transform='translate(0,-14)'>" ++ label 55 0 "1" 11 ++ "</g>" ++
      label 55 4 "0" 11 ++ label 55 21 "S" 11
  | _ => ""

/-- Identify a formal inside the instance and its actual in the current
sheet. Intermediate expression wires have no independent VHDL declaration. -/
private def portTitle (sheet : Sheet) (node : Node) (pin : Pin) (input : Bool) : String :=
  let direction := if input then "IN" else "OUT"
  let owner := if node.child.isSome then node.title ++ "." else ""
  let actual := sheet.names[pin.wire]?.map (fun name => " · " ++ name)
  escape s!"{direction} {owner}{pin.label}{actual.getD ""} · wire {pin.wire}"

/-- Each control and data terminal receives its own wire and label. -/
private def pinRows (sheet : Sheet) (node : Node) (box : Box) (pins : Array Pin) (input : Bool) : String := Id.run do
  let mut result := ""
  for pin in pins, j in [:pins.size] do
    let y := terminalY {box with y := 0} pins.size j
    let stroke := if input then s!"M0 {y} H10" else s!"M134 {y} H144"
    let text := if input then label 15 (y + 4) (clip pin.label 9) 11 "start"
      else label 129 (y + 4) (clip pin.label 8) 11 "end"
    let title := portTitle sheet node pin input
    let x := if input then 0 else 72
    let hit := s!"<rect x='{x}' y='{y - 8}' width='72' height='16' stroke='none' fill='transparent'/>"
    result := result ++ s!"<g data-port='true'><title>{title}</title>" ++
      hit ++ line stroke ++ text ++ "</g>"
  return result

/-- A hierarchical block, an arithmetic operation or a storage element. -/
private def block (sheet : Sheet) (box : Box) (node : Node) : String :=
  let title := if node.child.isSome then "▸ " ++ node.title else node.title
  s!"<rect x='10' y='15' width='124' height='{box.height - 30}' rx='5'/>" ++
    label 72 29 (clip title 15) 12 ++
    pinRows sheet node box node.inputs true ++ pinRows sheet node box node.outputs false

/-- A compact signal name below the corresponding operation. -/
private def caption (box : Box) (node : Node) : String :=
  if node.symbol matches .input | .output | .literal then "" else
  let name := (node.path.splitOn ".").getLast?.getD node.path
  let text := if node.child.isSome then node.detail else name
  label 72 (box.height - 3) (clip (text.replace "ordinal:" "#") 18) 11

/-- Preservation and differences remain legible without relying on color. -/
private def badge (node : Node) : String :=
  if node.kept then label 72 11 "KEEP" 10
  else match node.change with
  | .same => ""
  | .removed => label 72 11 "REMOVED" 10
  | .rewritten => label 72 11 "CHANGED" 10

/-- Draw one focusable symbol with a stable diagram-local index. -/
private def symbol (sheet : Sheet) (node : Node) (box : Box) (id : Nat) : String :=
  let color := if node.kept then "var(--lv-keep,#08786a)"
    else if node.change == .removed then "var(--lv-removed,#b63747)"
    else if node.change == .rewritten then "var(--lv-changed,#925400)"
    else "var(--lv-ink,#273955)"
  let glyph := primitive node
  let body := if glyph.isEmpty then block sheet box node
    else s!"<g transform='translate(0,{box.height / 2})'>{glyph}</g>"
  let (port,title) := match node.symbol with
    | .input => (" data-port='true'",portTitle sheet node node.outputs[0]! true)
    | .output => (" data-port='true'",portTitle sheet node node.inputs[0]! false)
    | _ => ("",escape (node.title ++ " · " ++ node.path))
  s!"<g{port} data-node='{id}' tabindex='0' role='button' transform='translate({box.x},{box.y})' color='{color}' stroke='currentColor'>" ++
    s!"<title>{title}</title><rect width='144' height='{box.height}' rx='7' fill='transparent' stroke='none'/>" ++
    body ++ caption box node ++ badge node ++ "</g>"

/-- Use a wider invisible hit target so thin wire segments are selectable. -/
private def connection (sheet : Sheet) (e : Wire) (id : Nat) (path : String) : String :=
  let fromNode := sheet.nodes[e.driver]!
  let toNode := sheet.nodes[e.sink]!
  let title := escape s!"{fromNode.path} → {toNode.path} · {toNode.inputs[e.input]!.label}"
  s!"<g data-wire='{id}' stroke='var(--lv-wire,#657b99)' fill='none'><title>{title}</title>" ++
    s!"<path d='{path}' stroke-width='10' stroke='transparent'/><path d='{path}'/></g>"

/-- Render the complete instance at natural size, independent of editor zoom. -/
def renderSvg (sheet : Sheet) : String := Id.run do
  let drawing := layout sheet
  let w := drawing.width
  let h := drawing.height
  let mut svg := s!"<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 {w} {h}' width='{w}' height='{h}' font-family='monospace' stroke-width='1.7' stroke-linejoin='round' fill='var(--lv-paper,#ffffff)'>"
  svg := svg ++ s!"<title>{escape sheet.path}</title><rect width='100%' height='100%'/>"
  for e in sheet.wires, d in drawing.routes, i in [:sheet.wires.size] do
    svg := svg ++ connection sheet e i d
  for (x,y) in drawing.junctions do
    svg := svg ++ s!"<circle cx='{x}' cy='{y}' r='3' fill='var(--lv-wire,#657b99)' pointer-events='none'/>"
  for node in sheet.nodes, box in drawing.boxes, i in [:sheet.nodes.size] do
    svg := svg ++ symbol sheet node box i
  return svg ++ "</svg>"

end LeanVHDL.Widgets.Netlist
