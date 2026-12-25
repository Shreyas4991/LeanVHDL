/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Simulation.Viewport.Rules

/-!
# Reads and updates in protected designs

The checker visits typed references before any process starts. A reference
carries the declaration it denotes and the site at which it was used. The
direction of an assignment or formal parameter determines the operation.
Index expressions and slice bounds are reads even on a write-only target.
-/

namespace LeanVHDL.Simulation.Viewport.Policy

open ResolvedCore ResolvedCore.Semantic

mutual

/-- Preserve the site of a selection through a renamed array or record.
An alias can have been declared inside a different envelope from its use. -/
partial def expression (p : Policy) (e : Semantic.Expr) (mode : PortMode := .in_)
    (site : Option Origin := none) : Bool := Id.run do
  let origin := site.getD e.origin
  if e.receiver.any (fun id => !p.reference id origin .inout) then return false
  let read := fun x => p.expression x
  let base := fun x => p.expression x mode (some origin)
  return match e.term with
    | .literal _ | .nameOf .. => true
    | .reference id => p.reference id origin mode
    | .index value indices => base value && indices.all read
    | .slice value bounds => base value && p.range bounds
    | .field value _ | .arrayView _ value | .checkSubtype _ value
    | .qualify _ value | .convert _ value => base value
    | .dereference value => read value
    | .allocate _ value => value.all read
    | .call (.primitive _) args | .attribute_ (.subtype _) _ args => args.all read
    | .call (.declaration id) args => p.call id args
    | .attribute_ (.value value) _ args => read value && args.all read
    | .aggregate items => items.all fun item =>
      item.choices.all p.choice && p.expression item.value mode

/-- Procedures may update their actuals. The checked profile includes the
defaulted and reordered arguments in formal order. -/
partial def call (p : Policy) (id : DeclId) (args : List Semantic.Expr) : Bool :=
  match p.lib.bindings[id.index]?.join with
  | some (.callable sig) =>
    sig.parameters.length == args.length &&
    (sig.parameters.zip args).all fun (formal, actual) => p.expression actual formal.mode
  | _ => false

/-- Check the two endpoints and the expression supplying the direction. -/
partial def range (p : Policy) (r : DiscreteRange) : Bool :=
  p.expression r.left && p.expression r.right && r.ascending.all (fun e => p.expression e)

/-- A record field designator is a choice without a value read. -/
partial def choice (p : Policy) : Choice → Bool
  | .range r => p.range r
  | .value e => p.expression e
  | .others | .field _ => true

end

/-- Include rejection limits and delays even though they need not contribute
to a concurrent assignment's sensitivity. -/
private def transactions (p : Policy) (mode : Behavior.DelayMode) (wave : Behavior.Waveform) : Bool :=
  let read := fun e => p.expression e
  let delay := match mode with
    | .transport => true
    | .inertial time => time.all read
  delay && match wave with
    | .unaffected => true
    | .transactions items => items.all fun t => t.value.all read && t.after.all read

/-- Validate all branches, including those unreachable in this particular
simulation. Implicit processes use the same assignments and calls. -/
partial def statement (p : Policy) (s : Behavior.Statement) : Bool := Id.run do
  if s.receiver.any (fun id => !p.reference id s.origin .inout) then return false
  let read := fun e => p.expression e
  let write := fun e => p.expression e .out
  return match s.node with
    | .null_ => true
    | .assignVariable target value | .force target _ value => write target && read value
    | .release target _ => write target
    | .assignSignal target mode wave => write target && p.transactions mode wave
    | .branch test yes no => read test && yes.all p.statement && no.all p.statement
    | .case_ _ selector arms => read selector && arms.all fun arm =>
      arm.choices.all p.choice && arm.statements.all p.statement
    | .loop_ _ scheme body => body.all p.statement && match scheme with
      | .forever => true
      | .while_ test => read test
      | .for_ _ r => p.range r
    | .next_ _ test | .exit_ _ test | .return_ test => test.all read
    | .wait signals condition timeout => signals.all read && condition.all read && timeout.all read
    | .assert_ test msg severity => read test && msg.all read && severity.all read
    | .report msg severity => read msg && severity.all read
    | .call id args => p.call id args

/-- Check initializers, external file names and subprogram defaults.
Alias expressions are checked at the point of use after name resolution. -/
private def binding (p : Policy) : Binding → Bool
  | .object obj => obj.initial.all (fun e => p.expression e) &&
    obj.opening.all (fun f => p.expression f.mode && p.expression f.name)
  | .callable sig => sig.parameters.all fun f => f.defaultValue.all (fun e => p.expression e)
  | .subtype _ | .alias_ _ | .arrayAlias _ | .enumeration .. | .unit .. => true

/-- Declarative expressions can run before the first process activation. -/
def declarations (p : Policy) : Bool :=
  p.lib.bindings.all (·.all p.binding) &&
  p.lib.attributes.all (fun a => p.expression a.value) &&
  p.lib.subtypes.all fun s => match s.constraint with
    | .scalar r => p.range r
    | .array indices => indices.all (·.all p.range)
    | .none | .record _ => true

end LeanVHDL.Simulation.Viewport.Policy
