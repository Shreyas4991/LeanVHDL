/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Extract
import LeanVHDL.CircuitIR.Netlist.Interface

/-!
# Flat Verilog for resolved IEEE circuits

Each independent contribution becomes a continuous assignment. A top-level
pad is an inout wire. For registered tri-state assignments the exporter
stores data and output enable separately and places the high-impedance
choice on the wire. The hardware profile requires strong binary controls.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore

namespace Export

/-- Distinguish generated internal names from flattened source port names. -/
private def name (m : Machine) (i : Fin m.signals.size) : String :=
  let sig := m.signals[i]
  if sig.boundary then
    sig.info.selection.foldl (fun s j => s ++ s!"__{j}") (Netlist.Verilog.identifier sig.info.name)
  else s!"_wire{i.val}"

/-- Verilog cannot represent all IEEE strengths and initialization states. -/
private def literal : Logic → Except String String
  | .zero => pure "1'b0"
  | .one => pure "1'b1"
  | .z => pure "1'bz"
  | v => throw s!"unsupported resolved RTL literal '{v.toChar}'"

private def symbol : Op → String
  | .and => "&"
  | .or => "|"
  | .xor => "^"

/-- Emit one data expression using the same scalar order as extraction. -/
private def expression (pin : Fin n → String) : Term n → Except String String
  | .literal v => literal v
  | .read i => pure (pin i)
  | .inv x => return s!"~({← expression pin x})"
  | .binary op x y => return s!"({← expression pin x} {symbol op} {← expression pin y})"
  | .select c v a b => return s!"(({← expression pin c} === {← literal v}) ? {← expression pin a} : {← expression pin b})"

/-- Move explicit releases from a register's data path to its enable.
The unused data value while disabled is zero. -/
private def splitDrive : Term n → Term n × Term n
  | .literal .z => (.literal .zero, .literal .zero)
  | .select c v a b =>
    let (x,ex) := splitDrive a
    let (y,ey) := splitDrive b
    (.select c v x y, .select c v ex ey)
  | x => (x, .literal .one)

/-- Emit a state element without inventing a power-up value for U. -/
private def register (pin : Fin n → String) (label : String) (r : Register n)
    (initial : Logic) (data : Term n) : Except String String := do
  let init ← if initial == .u then pure "" else pure (" = " ++ (← literal initial))
  let edge := if r.rising then "posedge" else "negedge"
  return s!"  reg {label}{init};\n  always @({edge} {pin r.clock}) {label} <= {← expression pin data};"

/-- Never merge separate drivers into an ordered conditional. -/
private def driver (pin : Fin n → String) (i : Fin n) (k : Nat) (d : Driver n) :
    Except String String := do
  let assign := fun rhs => s!"  assign {pin i} = {rhs};"
  let some r := d.register | return assign (← expression pin d.data)
  let q := s!"_state{i.val}_{k}"
  unless r.initial == .z || d.data.releases do
    return (← register pin q r r.initial d.data) ++ "\n" ++ assign q
  let (data,enable) := splitDrive d.data
  let init := if r.initial == .z then Logic.zero else r.initial
  let active := if r.initial == .z then Logic.zero else Logic.one
  let a ← register pin q r init data
  let b ← register pin (q ++ "_oe") r active enable
  return a ++ "\n" ++ b ++ "\n" ++ assign s!"{q}_oe ? {q} : 1'bz"

/-- Reject preservation settings before flattening any module. -/
private def checkPreservation (m : Machine) : Except String Unit := do
  let lib := m.source.resolved.design.program.behavior.library
  for a in lib.attributes do
    let key := lib.names.declarations[a.attributeId.index]!.name.key
    if ["id:keep","id:dont_touch","id:preserve","id:keep_hierarchy"].contains key then
      throw "resolved RTL cannot flatten a design with preservation attributes"

/-- Preserve every top-level terminal once, including bidirectional pins. -/
def render (m : Machine) : Except String String := do
  checkPreservation m
  let pin := name m
  let indices := List.finRange m.signals.size
  let ports := indices.filter fun i => m.signals[i].boundary
  let labels := ports.map pin
  unless labels.eraseDups.length == labels.length do throw "duplicate resolved port name"
  let header := ports.map fun i =>
    let direction := match m.signals[i].info.mode with
      | .in_ => "input"
      | .inout => "inout"
      | _ => "output"
    s!"  {direction} wire {pin i}"
  let mut lines := #[]
  for i in indices do
    unless m.signals[i].boundary do lines := lines.push s!"  wire {pin i};"
  for i in indices do
    for (d,k) in (m.graph i).drivers.zipIdx do
      lines := lines.push (← driver pin i k d)
  let top := Netlist.Verilog.identifier m.source.info.entity
  return s!"module {top} (\n" ++ String.intercalate ",\n" header ++ "\n);\n" ++
    String.intercalate "\n" lines.toList ++ "\nendmodule\n"

end Export

/-- Emit flat wires, gates and registers for the hardware subset. -/
def Machine.toVerilog (m : Machine) : Except String String := Export.render m

end LeanVHDL.CircuitIR.Resolved
