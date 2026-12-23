/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Expressions

/-!
# Combinational subprogram calls

A call creates a fresh local frame keyed by the declarations in the body.
Variable parameters copy back on return. A signal formal addresses the
caller's pending writes. The active body stack rejects recursive expansion.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- A pending signal update at the end of one process activation. -/
structure Write (n : Nat) where
  /-- Index in the shared net catalogue. -/
  target : Fin n
  /-- Selected VHDL leaf on the left of the assignment. -/
  output : PortInfo
  /-- Data sampled when the write is enabled. -/
  data : Formula n
  /-- True exactly on paths that assign the target. -/
  enable : Formula n := .constant true
  /-- Preserve source timing on every possible path. -/
  assignments : List Assignment := []

/-- The state of symbolic execution at a statement boundary. -/
structure Frame (n : Nat) where
  /-- Last pending assignment to each signal leaf. -/
  writes : List (Write n) := []
  /-- Local variables definitely assigned on entry to the next statement. -/
  locals : Locals n := []
  /-- A function return value, available only when all paths return. -/
  result : Option (List (Formula n)) := none
  /-- Set when branches disagree about whether control has returned. -/
  partialReturn : Bool := false

/-- A bounded executor supplied by the enclosing statement compiler. -/
abbrev Runner (n : Nat) :=
  Context n → Frame n → List Behavior.Statement → Result (Frame n)

/-- Return the actual signal targeted by a whole signal formal. -/
def Context.target (ctx : Context n) (e : Expr) : Expr :=
  match e.term with
  | .reference id => (ctx.targets.lookup id).getD e
  | _ => e

/-- Write a variable or a statically selected part in the current activation. -/
def setVariable (ctx : Context n) (locals : Locals n) (e : Expr)
    (value : List (Formula n)) : Result (Locals n) := do
  let d := ctx.checked.design
  let target := instantiate d ctx.params e
  let r ← localRegion d ctx.owner ctx.shapes d.limits.maxDepth target
  replaceLocal locals r value e.origin

/-- The declarations in a completion can differ from those in the specification. -/
private structure Call where
  /-- Declaration that owns the executable body. -/
  id : DeclId
  /-- Body, including local scope and sequential statements. -/
  body : Behavior.Body
  /-- Ordered formals of the body. -/
  formals : List Formal

/-- Select the body before assigning any parameter values. -/
private def resolve (ctx : Context n) (id : DeclId) (args : List Expr)
    (origin : Origin) : Result Call := do
  let program := ctx.checked.design.program.behavior
  let some body := program.bodyFor? id | fail "missing subprogram body" origin
  let .subprogram owner := body.owner | fail "invalid subprogram owner" origin
  if ctx.active.contains owner then fail "recursive subprogram in RTL" origin
  let .callable sig ← Behavior.binding program.library owner | fail "missing call profile" origin
  if sig.result.isSome && !sig.pure_ then fail "impure function in RTL" origin
  unless sig.parameters.length == args.length do fail "subprogram arity mismatch" origin
  return ⟨owner,body,sig.parameters⟩

/-- Constrain a formal in its own declared direction. An unconstrained
array obtains bounds from the actual at this particular call site. -/
private def formalShape (ctx : Context n) (formal : Formal) (arg : Expr) :
    Result Concurrent.SubtypeInstance := do
  let d := ctx.checked.design
  let declared ← Concurrent.specialize d ctx.owner formal.subtype
  if !declared.indices.isEmpty then return declared
  if let .array .. := d.program.behavior.library.types[declared.type.template.index]!.shape then
    let actual ← match arg.term with
      | .reference id => match ctx.shapes.lookup id with
        | some s => pure s
        | none => Concurrent.inferExpressionSubtype d ctx.owner arg
      | _ => Concurrent.inferExpressionSubtype d ctx.owner arg
    return ← Concurrent.specialize d ctx.owner formal.subtype (some actual)
  return declared

/-- Initialize explicit subprogram-local variables on each call. There is
no implicit carry-over of a previous invocation's variables. -/
private def initializeLocals (ctx : Context n) (call : Call) (initial : Locals n) : Result (Locals n) := do
  let lib := ctx.checked.design.program.behavior.library
  let mut locals := initial
  for id in lib.names.scopes[call.body.scope.index]!.declarations do
    if (locals.lookup id).isSome then continue
    let some (.object obj) := lib.bindings[id.index]?.join | continue
    if ![.variable, .constant].contains obj.class_ then continue
    if let some e := obj.initial then
      let bits ← ctx.bits e locals
      locals := (id, bits.map some) :: locals
  return locals

/-- Bind values by declaration and keep signal outputs connected to their
actuals. Reject copy-out conversions until they have an explicit circuit. -/
private def bind (ctx : Context n) (call : Call) (args : List Expr)
    (values : List (Option (List (Formula n)))) : Result (Context n × Locals n) := do
  let mut sub := {ctx with active := call.id :: ctx.active, params := [], shapes := [], targets := []}
  let mut locals := []
  for f in call.formals, arg in args, value in values do
    let some id := f.declaration | fail "missing body formal" arg.origin
    if arg.copyOut.isSome then fail "copy-out conversion in RTL" arg.origin
    let shape ← formalShape ctx f arg
    sub := {sub with shapes := (id,shape) :: sub.shapes}
    let width := Concurrent.leafCount 1024 shape
    let slots := (value.map (·.map some)).getD (List.replicate width none)
    unless slots.length == width do fail "formal parameter width mismatch" arg.origin
    locals := (id,slots) :: locals
    if f.class_ == .signal && f.mode != .in_ then
      sub := {sub with targets := (id, ctx.target arg) :: sub.targets}
  return (sub, ← initializeLocals sub call locals)

/-- Evaluate a pure function in its own activation. -/
def invokeFunction (ctx : Context n) (run : Runner n) (id : DeclId) (args : List Expr)
    (values : List (List (Formula n))) (origin : Origin) : Result (List (Formula n)) := do
  let call ← resolve ctx id args origin
  let (sub,locals) ← bind ctx call args (values.map some)
  let frame ← run sub {locals} call.body.statements
  unless frame.writes.isEmpty do fail "function contains a signal write" origin
  let some result := frame.result | fail "function must return on all paths" origin
  return result

/-- Copy input values before the call. Only variable outputs copy back.
Signal writes remain pending and never forward to reads in the caller. -/
def invokeProcedure (ctx : Context n) (run : Runner n) (frame : Frame n)
    (id : DeclId) (actuals : List Expr) (origin : Origin) : Result (Frame n) := do
  let args := actuals.map (instantiate ctx.checked.design ctx.params)
  let call ← resolve ctx id args origin
  let mut values := []
  for f in call.formals, arg in args do
    let value ← if f.mode == .out then pure none else some <$> ctx.bits arg frame.locals
    values := value :: values
  let (sub,locals) ← bind ctx call args values.reverse
  let result ← run sub {locals, writes := frame.writes} call.body.statements
  let mut updated := frame.locals
  for f in call.formals, arg in args do
    if f.class_ != .variable || f.mode == .in_ then continue
    let some formal := f.declaration | fail "missing output variable" origin
    let some slots := result.locals.lookup formal | fail "output variable is not fully assigned" origin
    updated ← setVariable ctx updated arg (← requireBits slots origin)
  return {frame with writes := result.writes, locals := updated}

end LeanVHDL.CircuitIR.Netlist.Lowering
