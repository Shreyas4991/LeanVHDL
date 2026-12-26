/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Plan
import LeanVHDL.CircuitIR.Netlist.Modules

/-!
# Flat and hierarchical Verilog for resolved IEEE circuits

Each independent contribution becomes a continuous assignment. A top-level
pad is an inout wire. For registered tri-state assignments the exporter
stores data and output enable separately and places the high-impedance
choice on the wire. The hardware profile requires strong binary controls.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore

namespace Export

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
    (initial : Logic) (data : Term n) (keep : Bool) : Except String String := do
  let init ← if initial == .u then pure "" else pure (" = " ++ (← literal initial))
  let edge := if r.rising then "posedge" else "negedge"
  return s!"  {Netlist.Verilog.wireConstraint keep}reg {label}{init};\n  always @({edge} {pin r.clock}) {label} <= {← expression pin data};"

/-- Never merge separate drivers into an ordered conditional. -/
private def driver (pin : Fin n → String) (i : Fin n) (label : String) (d : Driver n) (keep : Bool) :
    Except String String := do
  let assign := fun rhs => s!"  assign {pin i} = {rhs};"
  let some r := d.register | return assign (← expression pin d.data)
  let q := label
  unless r.initial == .z || d.data.releases do
    return (← register pin q r r.initial d.data keep) ++ "\n" ++ assign q
  let (data,enable) := splitDrive d.data
  let init := if r.initial == .z then Logic.zero else r.initial
  let active := if r.initial == .z then Logic.zero else Logic.one
  let a ← register pin q r init data keep
  let b ← register pin (q ++ "_oe") r active enable keep
  return a ++ "\n" ++ b ++ "\n" ++ assign s!"{q}_oe ? {q} : 1'bz"

/-- A child drive used only as a contribution can connect directly to
its receiving wire. This preserves high impedance through module boundaries.
The separate readback is never joined. A converter that computes a new
value still has its own expression and source wire. -/
private def connectDrives (m : Machine) (parts : List (Module m.signals.size)) :
    List (Module m.signals.size) := Id.run do
  let mut uses : Std.HashMap Nat Nat := {}
  for part in parts do
    for j in part.operands do uses := uses.insert j.val (uses.getD j.val 0 + 1)
  return parts.map fun part => Id.run do
    let mut joins := {}
    for (i,e) in part.logic do
      for d in e.drivers do
        if d.register.isSome then continue
        let .read j := d.data | continue
        if m.effective j == j || uses[j.val]? != some 1 then continue
        joins := joins.insert j.val i
    return {part with joins}

/-- Use local numbering for registers so repeated instances can share
one definition. Each contribution still gets its own continuous assignment. -/
private def body (keep : Std.HashSet Nat) (optimize : Bool) (names : Std.HashMap Nat String)
    (part : Module n) : Result (Array String) := do
  let pin := fun i : Fin n => names[i.val]!
  let mut lines := #[]
  for (i,e) in part.logic do
    let kept := keep.contains i.val
    for d in e.drivers do
      if let .read j := d.data then
        if part.joins[j.val]? == some i then continue
      let value := d.expression optimize kept
      let label := s!"_state{lines.size}"
      match driver pin i label {d with data := value} kept with
      | .ok line => lines := lines.push line
      | .error msg => Netlist.Lowering.fail msg d.origin
  return lines

/-- All module names, private links, preservation directives and instance
connections pass through the same linker as binary circuits. -/
def render (m : Machine) (hierarchical optimize : Bool) (flatten paths : List String) :
    Result String := do
  let plan ← Plan.build m hierarchical optimize flatten paths
  Netlist.Verilog.renderBlocks (connectDrives m plan.modules) m.source.info.entity plan.keep (body plan.keep optimize)

end Export

/-- Emit flat or hierarchical logic with one contribution per driver. -/
def Machine.toVerilog (m : Machine) (hierarchical := false) (optimize := false)
    (flatten : List String := []) (dontTouch : List String := []) : Except String String :=
  (Export.render m hierarchical optimize flatten dontTouch).mapError fun errors =>
    String.intercalate "\n" (errors.map (·.message))

end LeanVHDL.CircuitIR.Resolved
