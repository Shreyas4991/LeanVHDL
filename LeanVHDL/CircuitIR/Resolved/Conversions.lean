/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Layout
import LeanVHDL.CircuitIR.Netlist.PortConversions

/-!
# Resolved connections with port conversions

The common converter elaborates pure functions in the caller's scope,
including the selected argument's bounds. The adapter below supplies the
two views of a bidirectional pin and interprets the resulting structural
operators with IEEE tables before any Boolean optimization can run.
-/

namespace LeanVHDL.CircuitIR.Resolved.Lowering

open ResolvedCore

/-- Preserve lane numbering so gate outputs index the original signal table. -/
private def view (s : Signal) : Netlist.Net :=
  let role := if s.readback then Netlist.WireRole.effective
    else if !s.boundary && s.info.mode == .inout then .driving else .shared
  let v : Netlist.View := {leaf := s.leaf, info := s.info, role}
  {source := v, views := #[v]}

/-- Only accept operations whose original logic meaning survives lowering.
In particular, arithmetic and Boolean comparisons cannot be reinterpreted
as nine-valued signal operations. -/
private def structural (site : Origin) : Netlist.Formula n → Result (Term n)
  | .read i _ => pure (.read i)
  | .constant b => pure (.literal (if b then .one else .zero))
  | .not x => return .inv (← structural site x)
  | .binary op x y => do
    let a ← structural site x
    let b ← structural site y
    match op with
    | .and => return .binary .and a b
    | .or => return .binary .or a b
    | .xor => return .binary .xor a b
    | .nand => return .inv (.binary .and a b)
    | .nor => return .inv (.binary .or a b)
    | .xnor => return .inv (.binary .xor a b)
    | _ => reject "nonstructural comparison in port converter" site
  | _ => reject "nonstructural port converter on resolved circuit" site

/-- Each direction has its own implicit process ID after the explicit
processes. Multiple outward conversions may contribute to one bus. -/
def conversions (checked : Semantic.Concurrent.CheckedDesign) (l : Layout) :
    Result (List (Fin l.signals.size × Driver l.signals.size)) := do
  if l.design.converted.isEmpty then return []
  let gates ← Netlist.Lowering.portGates checked (l.signals.map view) .binary
  have size : (l.signals.map view).size = l.signals.size := Array.size_map
  let aligned : List (Netlist.Gate l.signals.size) := size ▸ gates
  aligned.mapM fun g => do
    let data ← structural g.output.origin g.expression
    return (g.target, {id := .process g.process.index, data, origin := g.output.origin})

end LeanVHDL.CircuitIR.Resolved.Lowering
