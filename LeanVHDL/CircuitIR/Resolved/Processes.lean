/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Resolved.Layout
import LeanVHDL.CircuitIR.Netlist.Catalog

/-!
# From process assignments to individual drivers

A process owns at most one driver per target lane. Sequential assignments
replace the value of that driver. A complete conditional selects between
two expressions for the same source. Only distinct processes introduce
new contributions to a resolved wire.
-/

namespace LeanVHDL.CircuitIR.Resolved

open ResolvedCore

open Semantic

namespace Lowering

/-- Collect the scalar logic elements of a static vector or scalar. -/
private def literal (value : Semantic.Value) (origin : Origin) : Result (List (Term n)) := do
  let values := match value with
    | .array xs => xs
    | scalar => [scalar]
  values.mapM fun v => return .literal (← level v origin)

/-- Interpret supported operators through their resolved declarations. -/
private def operation (l : Layout) (f : Callee) : Result String :=
  Netlist.Lowering.operator l.design.program.behavior.library f

/-- Scalarize a data path, preserving its VHDL element order. -/
private def bits (l : Layout) (owner : InstanceId) :
    Nat → Semantic.Expr → Result (List (Term l.signals.size))
  | 0, e => reject "expression depth exceeded" e.origin
  | fuel+1, e => do
    unless e.type == Builtin.logic || e.type == Builtin.logicVector do
      reject "expected IEEE logic data" e.origin
    let lower := bits l owner fuel
    match e.term with
    | .checkSubtype _ x | .arrayView _ x => lower x
    | .call f [x] =>
      unless (← operation l f) == "not" do reject "unsupported unary operator" e.origin
      return (← lower x).map Term.inv
    | .call f [x,y] =>
      let a ← lower x
      let b ← lower y
      let op ← operation l f
      if op == "&" then return a ++ b
      unless a.length == b.length do reject "operator width mismatch" e.origin
      let gate ← match op with
        | "and" => pure Op.and
        | "or" => pure Op.or
        | "xor" => pure Op.xor
        | _ => reject "unsupported logical operator" e.origin
      return a.zipWith (Term.binary gate) b
    | _ =>
      if e.staticness != .dynamic then
        return ← literal (← Concurrent.evaluate l.design owner e) e.origin
      return (← l.select owner e true).map Term.read

/-- Only exact scalar equality is a branch predicate in this profile. -/
private def guardTest (l : Layout) (owner : InstanceId) (e : Semantic.Expr) :
    Result (Term l.signals.size × Logic) := do
  let .call f [a,b] := e.term | reject "expected a scalar equality" e.origin
  unless (← operation l f) == "=" do reject "expected equality" e.origin
  let lower := bits l owner l.design.limits.maxDepth
  match ← lower a, ← lower b with
  | [x], [.literal v] | [.literal v], [x] => return (x,v)
  | _, _ => reject "compare one signal with a literal" e.origin

/-- Pending expressions indexed by the local driving lane. -/
private abbrev Writes (n : Nat) := List (Fin n × Term n)

/-- Merge branches after resolving assignment priority on each path. -/
private def merge (test : Term n) (level : Logic) (a b : Writes n) (origin : Origin) :
    Result (Writes n) := do
  unless a.length == b.length do reject "incomplete driver assignment" origin
  a.mapM fun (i,x) => do
    let some y := b.lookup i | reject "incomplete driver assignment" origin
    return (i,.select test level x y)

/-- Lower an assignment only when it has no delay or disconnection semantics. -/
private def assign (l : Layout) (owner : InstanceId) (target value : Semantic.Expr)
    (prior : Writes l.signals.size) : Result (Writes l.signals.size) := do
  let pins ← l.select owner target false
  let data ← bits l owner l.design.limits.maxDepth value
  unless data.length == pins.length do reject "assignment width mismatch" target.origin
  return pins.zip data ++ prior.filter (fun p => !pins.contains p.1)

/-- Process source order within one activation. -/
private def statements (l : Layout) (owner : InstanceId) :
    Nat → List Behavior.Statement → Writes l.signals.size → Result (Writes l.signals.size)
  | 0, _, _ => reject "statement depth exceeded"
  | fuel+1, code, initial => do
    let mut pending := initial
    for s in code do
      match s.node with
      | .null_ => continue
      | .assignSignal target (.inertial none) (.transactions [⟨some value,none⟩]) =>
        pending ← assign l owner target value pending
      | .branch condition yes no =>
        let (test,v) ← guardTest l owner condition
        let path := fun arm => statements l owner fuel arm pending
        pending ← merge test v (← path yes) (← path no) s.origin
      | _ => reject "expected an undelayed assignment or complete conditional" s.origin
    return pending

/-- Accept an edge process only with a direct external clock. -/
private def edge (l : Layout) (owner : InstanceId) (condition : Semantic.Expr) :
    Result (Option (Fin l.signals.size × Bool)) := do
  let .call f [x] := condition.term | return none
  let name ← operation l f
  unless ["rising_edge","falling_edge"].contains name do return none
  let [i] ← l.select owner x true | reject "expected scalar clock" condition.origin
  let root ← readIndex l.design l.signals i
  unless l.signals[root].boundary && l.signals[root].info.mode == .in_ do
    reject "clock must be an external input" condition.origin
  return some (i,name == "rising_edge")

/-- Recognize the sensitivity-list and WAIT UNTIL forms of a register. -/
private def activation (l : Layout) (p : Concurrent.Process) (code : List Behavior.Statement) :
    Result (Option (Fin l.signals.size × Bool) × List Behavior.Statement) := do
  match code with
  | {node := .wait [] (some e) none, ..} :: rest =>
    let some trigger ← edge l p.owner e | reject "expected clock edge after WAIT UNTIL" e.origin
    return (some trigger, rest)
  | [{node := .branch e data [], ..}] =>
    if let some trigger ← edge l p.owner e then
      if let .absent := p.sensitivity then reject "edge process requires a sensitivity list" e.origin
      return (some trigger, data)
    return (none,code)
  | _ => return (none,code)

/-- An explicit sensitivity list must cover the clock or all combinational reads. -/
private def sensitivity (l : Layout) (p : Concurrent.Process)
    (clock : Option (Fin l.signals.size × Bool)) (writes : Writes l.signals.size) : Result Unit := do
  if let .absent := p.sensitivity then
    if clock.isNone then reject "missing process sensitivity"
  if let .explicit signals := p.sensitivity then
    let pins ← signals.flatMapM (fun x => l.select p.owner x true)
    let needed := match clock with
      | some (clk,_) => [clk]
      | none => writes.flatMap (fun (x : Fin l.signals.size × Term l.signals.size) => x.2.reads)
    unless needed.all pins.contains do reject "incomplete sensitivity list"

/-- Generate one source for each lane written by a process. -/
def processDrivers (l : Layout) (p : Concurrent.Process) (index : Nat) :
    Result (List (Fin l.signals.size × Driver l.signals.size)) := do
  if p.postponed then reject "postponed process"
  let code ← match p.code with
    | .equivalent statement none => pure [statement]
    | .body scope => do
      let some body := l.design.program.behavior.bodies.find? (·.scope == scope)
        | reject "missing process body"
      pure body.statements
    | _ => reject "guarded or implicit assignment"
  let (clock,body) ← activation l p code
  let writes ← statements l p.owner l.design.limits.maxDepth body []
  sensitivity l p clock writes
  return writes.map fun (i,data) =>
    let register : Option (Register l.signals.size) := clock.map fun (clk,rising) => ⟨clk,rising,l.signals[i].initial⟩
    (i,{id := .process index, data, register, origin := l.signals[i].info.origin})

end Lowering

end LeanVHDL.CircuitIR.Resolved
