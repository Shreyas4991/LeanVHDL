/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Processes
import LeanVHDL.CircuitIR.Resolved.Conversions
import LeanVHDL.ResolvedCore.Source

/-!
# Extraction of IEEE signal equations

Elaborated declarations determine which signals use resolution. Source
identity comes from process IDs and connected child leaves. The compiler
checks the complete driver inventory before constructing a schedule.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore

open Semantic

namespace Lowering

/-- A direct input follows the enclosing effective value. A driving port
contributes its local drive to its parent, never the parent's readback. -/
private def links (l : Layout) : Result (List (Fin l.signals.size × Driver l.signals.size)) := do
  let mut result := []
  for c in l.design.connections do
    let child ← indexOf l.signals c.formal
    let parent ← indexOf l.signals c.actual
    let input := l.signals[child].info.mode == .in_
    let (toPin,fromPin) := if input then (child,l.effective parent) else (parent,child)
    let driver : Driver l.signals.size :=
      {id := .port fromPin, data := .read fromPin, origin := l.signals[child].info.origin}
    result := (toPin,driver) :: result
    if l.effective child != child then
      let back := l.effective parent
      result := (l.effective child, {driver with id := .port back, data := .read back}) :: result
  return result.reverse

/-- A missing process write must never silently become a constant or
a disconnected bus. Compare with the semantic driver's target set. -/
private def collect (checked : Concurrent.CheckedDesign) (l : Layout) : Result (Array (List (Driver l.signals.size))) := do
  let mut result := Array.replicate l.signals.size []
  for (i,d) in ← links l do result := result.modify i.val (d :: ·)
  for (i,d) in ← conversions checked l do result := result.modify i.val (d :: ·)
  for p in l.design.processes, k in [:l.design.processes.size] do
    let writes ← processDrivers l p k
    let expected := l.design.drivers.toList.filter (·.process.index == k)
    unless writes.length == expected.length && writes.all (fun (i,_) =>
        expected.any (·.target == l.signals[i].leaf)) do reject "driver coverage mismatch"
    for (i,d) in writes do result := result.modify i.val (d :: ·)
  return result.map List.reverse

/-- The external environment and local sources meet exactly once at a pad. -/
private def equation (l : Layout) (i : Fin l.signals.size) (ds : List (Driver l.signals.size)) :
    Result (Equation l.signals.size) := do
  let sig := l.signals[i]
  let info := sig.info
  if sig.boundary && info.mode == .in_ then
    unless ds.isEmpty do reject "internally driven input" info.origin
    return .input
  if sig.boundary && info.mode == .inout then
    unless sig.resolved do reject "external bidirectional port requires IEEE resolution" info.origin
    return .pad ds
  if ds.isEmpty then
    let obj := l.design.objects[sig.leaf.object.index]!
    if info.mode == .in_ && obj.actual.any (·.expression.staticness != .dynamic) then
      return .single {id := .tie, data := .literal sig.initial, origin := info.origin}
    reject s!"undriven signal '{info.path}'" info.origin
  if sig.resolved then return .resolved ds
  let [d] := ds | reject "multiple drivers require IEEE resolution" info.origin
  return .single d

end Lowering

/-- Extract a checked circuit from the same hierarchy used by simulation. -/
def extract (checked : Concurrent.CheckedDesign) : Result Machine := do
  let source ← Source.capture checked checked.design.root
  let l ← Lowering.layout checked.design
  let drivers ← Lowering.collect checked l
  let equations ← Vector.ofFnM fun i : Fin l.signals.size =>
    Lowering.equation l i (drivers[i.val]?.getD [])
  let graph : Graph l.signals.size := equations.get
  let .ok schedule := check graph | Lowering.reject "cycle or duplicate source" source.info.origin
  return {source, signals := l.signals, effective := l.effective, graph, schedule}

/-- Compile a VHDL top for nine-valued execution, independently of export. -/
def compile (files : List SourceFile) (top : Concurrent.Top) : Except String Machine := do
  let format := SourceFile.formatDiagnostics files top.entity
  let design ← (Concurrent.elaborateFiles files top).mapError format
  (extract design).mapError format

end LeanVHDL.CircuitIR.Resolved
