/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Links

/-!
# Linking specialized Verilog modules

Each retained entity gets local names for its public ports and internal
wires. Child outputs supply drivers and child inputs consume them. The
linker checks these connections before emitting named associations. It
shares a module definition only when its specialization and complete
local implementation agree, including retained child specializations.
-/

namespace LeanVHDL.CircuitIR.Netlist.Verilog

open ResolvedCore Hierarchy

/-- Mark a physical structure for tools that recognize synthesis attributes. -/
def wireConstraint (active : Bool) : String :=
  if active then "(* keep = \"true\", dont_touch = \"true\" *) " else ""

/-- Retain marked module and instance boundaries in downstream tools. -/
private def boundaryConstraint (active : Bool) : String :=
  if active then "(* keep_hierarchy = \"yes\", dont_touch = \"true\" *) " else ""

/-- A child that has already been compiled, with this instance's actual nets. -/
private structure Child (n : Nat) where
  /-- True for an instance with a structural constraint. -/
  dontTouch : Bool
  /-- Shared module definition selected for this instance. -/
  definition : String
  /-- Original VHDL instance label. -/
  label : String
  /-- Per-instance wire identities, independent of definition reuse. -/
  ports : List (Port n)

/-- All drivers visible to the body, including outputs of promoted children. -/
private def drivers (part : Block n α) (children : List (Child n)) : List (Fin n) :=
  part.targets ++
    children.flatMap fun c => (c.ports.filter (!·.input)).flatMap (·.pins)

/-- A missing pin would otherwise become an implicit, undriven Verilog wire. -/
private def validate (part : Block n α) (children : List (Child n)) (targets : List (Fin n)) :
    Result Unit := do
  let mut available : Std.HashSet Nat := {}
  for p in part.ports do
    if p.input then
      for pin in p.pins do available := available.insert pin.val
  for pin in targets do
    if available.contains pin.val then
      Lowering.fail s!"multiple drivers in '{part.info.path}' for net {pin.val}" part.info.origin
    available := available.insert pin.val
  let reads := part.reads ++
    children.flatMap fun c => (c.ports.filter (·.input)).flatMap (·.pins)
  for pin in reads do
    unless available.contains pin.val do
      Lowering.fail s!"missing driver in '{part.info.path}' for net {pin.val}" part.info.origin

/-- Allocate local wires in driver order. Global net indices never enter
the text used to compare definitions. -/
private def layout (keep : Std.HashSet Nat) (part : Block n α) (targets : List (Fin n)) :
    Result (Std.HashMap Nat String × Array String) := do
  let mut names : Std.HashMap Nat String := {}
  let mut lines := #[]
  for port in part.ports do
    for (pin,name) in port.bits do names := names.insertIfNew pin.val name
  for pin in targets do
    unless names.contains pin.val || part.joins.contains pin.val do
      let name := s!"_net{lines.size}"
      names := names.insert pin.val name
      lines := lines.push s!"  {wireConstraint (keep.contains pin.val)}wire {name};"
  for (fromPin,toPin) in part.joins do
    if names.contains fromPin then Lowering.fail "cannot redirect a public terminal" part.info.origin
    let mut dst := toPin
    for _ in [:part.joins.size] do
      let some next := part.joins[dst.val]? | break
      dst := next
    let some name := names[dst.val]? | Lowering.fail "invalid shared wire connection" part.info.origin
    names := names.insert fromPin name
  return (names,lines)

/-- The first bit of a Verilog concatenation connects to the formal's
left bound. The same rule works for inputs and output lvalues. -/
private def connection (names : Std.HashMap Nat String) (port : Port n) : String :=
  let bits := port.pins.map fun pin => names[pin.val]!
  let actual := match bits with
    | [bit] => bit
    | _ => "{" ++ String.intercalate ", " bits ++ "}"
  s!".{port.name}({actual})"

/-- Repeated labels from generates and promoted grandchildren share one
Verilog scope. Reserve port names and number subsequent uses of a label. -/
private def instances (names : Std.HashMap Nat String) (ports : List (Port n))
    (children : List (Child n)) : Array String := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  for port in ports do counts := counts.insert port.name 1
  let mut lines := #[]
  for child in children do
    let base := identifier child.label
    let i := counts.getD base 0 + 1
    counts := counts.insert base i
    let label := if i == 1 then base else s!"{base}__{i}"
    let args := String.intercalate ", " (child.ports.map (connection names))
    lines := lines.push s!"  {boundaryConstraint child.dontTouch}{child.definition} {label} ({args});"
  return lines

/-- The gate emitter receives a complete map of public and local names. -/
abbrev EmitBlock (n : Nat) (α : Type) := Std.HashMap Nat String → Block n α → Result (Array String)

/-- Construct the entire definition except for its eventual module name. -/
private def definitionBody (keep : Std.HashSet Nat) (emitLogic : EmitBlock n α) (part : Block n α)
    (children : List (Child n)) : Result String := do
  let targets := drivers part children
  validate part children targets
  let (names,decls) ← layout keep part targets
  let ports := part.ports.map fun p =>
    let protect := !p.input && p.pins.any fun i => keep.contains i.val
    if protect then "  " ++ wireConstraint true ++ p.declaration.trimAsciiStart.toString
    else p.declaration
  let header := if ports.isEmpty then " ();" else " (\n" ++ String.intercalate ",\n" ports ++ "\n);"
  let lines := decls ++ (← emitLogic names part) ++ instances names part.ports children
  return String.intercalate "\n" (header :: lines.toList ++ ["endmodule", ""])

/-- Architecture, evaluated generic values and exact definition text.
Hash collisions are resolved by equality of the complete key. -/
private def signature (info : ComponentInfo) (body : String) : String × String × String × String :=
  let params := (info.objects.filter (·.declaration.kind == .generic_)).map (·.object.initial)
  (info.entity, info.architecture, reprStr params, body)

/-- Compile bottom up. Keep the requested top name even in the presence
of a recursive entity instantiated with decreasing generic values. -/
def renderBlocks (parts : List (Block n α)) (top : String) (keep : Std.HashSet Nat)
    (emitLogic : EmitBlock n α) :
    Result String := do
  let mut children : Std.HashMap Nat (List (Child n)) := {}
  let mut known : Std.HashMap (String × String × String × String) String := {}
  let mut counts : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert (identifier top) 1
  let mut modules := #[]
  for part in routeBlocks parts do
    let body ← definitionBody keep emitLogic part (children.getD part.id.index [])
    let base := identifier part.info.entity
    let attr := boundaryConstraint part.dontTouch
    let key := signature part.info (attr ++ body)
    let name ← if let some previous := known.get? key then pure previous else do
      let i := counts.getD base 0 + 1
      let name := if part.parent.isNone || i == 1 then base else s!"{base}__{i}"
      counts := counts.insert base i
      known := known.insert key name
      modules := modules.push (attr ++ "module " ++ name ++ body)
      pure name
    if let some parent := part.parent then
      let child : Child n := ⟨part.dontTouch,name,part.label,part.ports⟩
      children := children.insert parent.index (child :: children.getD parent.index [])
  return String.intercalate "\n" modules.toList

/-- Binary gates have already passed the export checks before linking. -/
abbrev EmitLogic (n : Nat) := Std.HashMap Nat String → Part n → Array String

/-- Render Boolean parts through the same linker as resolved circuits. -/
def renderHierarchy (parts : List (Part n)) (top : String) (keep : Std.HashSet Nat)
    (emitLogic : EmitLogic n) : Result String :=
  renderBlocks (parts.map Part.block) top keep fun names block =>
    pure (emitLogic names {block.logic with ports := block.ports})

end LeanVHDL.CircuitIR.Netlist.Verilog
