/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Storage

/-!
# Combinational logic at port boundaries

A conversion maps a selected value to another selected value in the
enclosing instance. The two sides can have different widths and bounds.
An INOUT drives the caller through one path and reads the returned value
through another. The scheduler checks both paths together with ordinary
processes and storage.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- A type mark only changes the interpretation of a binary signal.
Check the mark's own constraints before connecting equal-width lanes. -/
private def checkMark (ctx : Context n) (source : Concurrent.Selected) (expr : Expr) :
    Result Unit := do
  let some sid := expr.subtype | fail "missing conversion subtype" expr.origin
  let d := ctx.checked.design
  let target := (← Concurrent.specialize d ctx.owner sid).fromActual source.subtype
  if scalarType expr.type && !fullBooleanDomain d.program.behavior.library target then
    fail "port conversion excludes a Boolean value" expr.origin
  unless Concurrent.compatible d.limits.maxDepth target {source.subtype with type := target.type} do
    fail "port conversion shape mismatch" expr.origin

/-- Bind the entire selected value as a local argument. In particular,
an outward converter sees the child's bounds even though the function
itself and its captured constants belong to the caller. -/
private def convertBits (ctx : Context n) (key : DeclId) (source : Concurrent.Selected)
    (expr : Expr) (value : List (Formula n)) : Result (List (Formula n)) := do
  if (denotedObject expr).isSome then return value
  let argument := fun (e : Expr) => {e with term := .reference key}
  let term ← match expr.term with
    | .call (.declaration id) [arg] => do
      let .callable fn ← Behavior.binding ctx.checked.design.program.behavior.library id
        | fail "missing port converter" expr.origin
      unless fn.pure_ do fail "impure function in port conversion" expr.origin
      pure (Term.call (.declaration id) [argument arg])
    | .convert t arg => do
      checkMark ctx source expr
      pure (Term.convert t (argument arg))
    | _ => fail "expected a unary port conversion" expr.origin
  let localCtx := {ctx with shapes := [(key, source.subtype)]}
  let run := statements ctx.checked.design.limits.maxDepth
  let caller := {localCtx with invoke := some (invokeFunction localCtx run)}
  caller.bits {expr with term} [(key, value.map some)]

/-- Use one implicit process identity per direction, following all explicit
process IDs. The source design retains its original converted connections. -/
private def conversionGates (ctx : Context n) (index : Nat)
    (port : Concurrent.ConvertedConnection) (outward : Bool) (expr : Expr) :
    Result (List (Gate n)) := do
  let d := ctx.checked.design
  let formal := d.objects[port.formal.index]!
  let (source, target, name, object) := if outward then
      (port.formalView, port.selection, port.actualName, port.actual)
    else (port.selection, port.formalView, port.formalName, port.formal)
  let inputs ← ctx.wires source.leaves (read := !outward)
  let outputs ← ctx.wires target.leaves (read := !outward)
  let value := inputs.map fun (pin, info) => Formula.read pin info
  let bits ← convertBits ctx formal.declaration source expr value
  unless bits.length == outputs.length do fail "port conversion width mismatch" expr.origin
  let original : Concurrent.Process := {
    owner := port.caller, postponed := false
    sensitivity := Concurrent.associationSensitivity d.program.behavior.library expr
    code := .association object name {owner := port.caller, expression := expr} }
  let info ← component ctx.checked port.caller
  return outputs.zipWith (fun (pin, output) expression =>
    {process := ⟨index⟩, original, info, target := pin, output, expression, assignments := []}) bits

/-- Include both directions in the normal single-driver and dependency
checks, including direct paths paired with a one-sided conversion. -/
def portGates (checked : Concurrent.CheckedDesign) (nets : Array Net) (encoding : StateEncoding) :
    Result (List (Gate nets.size)) := do
  let d := checked.design
  let mut gates := []
  for port in d.converted, i in [:d.converted.size] do
    let ctx := {checked, nets, encoding, size := rfl, owner := port.caller : Context nets.size}
    let index := d.processes.size + 2 * i
    if let some expr := port.conversion.outward then
      gates := (← conversionGates ctx index port true expr) :: gates
    if let some expr := port.conversion.inward then
      gates := (← conversionGates ctx (index+1) port false expr) :: gates
  return gates.reverse.flatten

end LeanVHDL.CircuitIR.Netlist.Lowering
