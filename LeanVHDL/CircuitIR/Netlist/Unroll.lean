/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL.CircuitIR.Netlist.Catalog

/-!
# Static loop parameters in circuit expressions

A loop iteration binds a declaration ID to a discrete value. Substitution
preserves the original signal objects and subtype bounds. Only operations on
static operands become static, so an initialized signal used as an index
cannot accidentally specialize the circuit to its power-up value.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- Loop parameters in scope, with the innermost binding first. -/
abbrev Parameters := List (DeclId × Value)

/-- Rebuild the forms that can contain an iteration parameter. Preserve
dynamic reads of all other objects. -/
private def specializeExpr (lib : Library) (params : Parameters) : Nat → Expr → Expr
  | 0, e => e
  | fuel+1, e =>
    let visit := specializeExpr lib params fuel
    let wrap := fun (ctor : Expr → Term) (arg : Expr) =>
      let v := visit arg
      {e with term := ctor v, staticness := v.staticness}
    match e.term with
    | .reference id =>
      match params.lookup id with
      | none => e
      | some v => {e with term := .literal v, staticness := .local}
    | .call f args =>
      let xs := args.map visit
      let level := if (operator lib f).isOk && !xs.isEmpty then
          xs.foldl (fun s x => s.join x.staticness) Staticness.local
        else e.staticness
      {e with term := .call f xs, staticness := level}
    | .checkSubtype id v => wrap (.checkSubtype id) v
    | .qualify id v => wrap (.qualify id) v
    | .convert t v => wrap (.convert t) v
    | .arrayView id v => wrap (.arrayView id) v
    | .field v field => {e with term := .field (visit v) field}
    | .index v xs => {e with term := .index (visit v) (xs.map visit)}
    | .slice v r =>
      {e with term := .slice (visit v) {r with left := visit r.left, right := visit r.right}}
    | .aggregate items =>
      {e with term := .aggregate (items.map fun item => {item with value := visit item.value})}
    | _ => e

/-- Substitute only when lowering inside a sequential FOR loop. -/
def instantiate (design : Concurrent.Design) (params : Parameters) (e : Expr) : Expr :=
  if params.isEmpty then e
  else specializeExpr design.program.behavior.library params design.limits.maxDepth e

/-- Enumerate a static discrete range in VHDL order. Bound nested expansion
by dividing the remaining budget among the iterations. -/
def iterations (design : Concurrent.Design) (owner : InstanceId) (params : Parameters)
    (range : DiscreteRange) (budget : Nat) (origin : Origin) : Result (List Value) := do
  let visit := instantiate design params
  let r := {range with left := visit range.left, right := visit range.right}
  if r.left.staticness == .dynamic || r.right.staticness == .dynamic then
    fail "dynamic loop bounds" origin
  let bounds ← Concurrent.evaluateBounds design owner r
  let some length := bounds.length | fail "invalid loop range" origin
  if length > budget then fail "loop expansion exceeds the design limit" origin
  let some start := rank? bounds.left | fail "invalid loop starting index" origin
  return (List.range length).map fun (i : Nat) =>
    let rank := if bounds.direction == .to then start + (i : Int) else start - (i : Int)
    match bounds.left with
    | .enumeration _ => .enumeration rank.toNat
    | _ => .number (Rat.ofInt rank)

end LeanVHDL.CircuitIR.Netlist.Lowering
