/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.CircuitIR.Netlist.Frame

/-!
# Combinational subprogram calls

A call creates a fresh local frame keyed by the declarations in the body.
Variable parameters copy back on return. A signal formal addresses the
caller's pending writes. The active body stack rejects recursive expansion.
-/

namespace LeanVHDL.CircuitIR.Netlist.Lowering

open ResolvedCore hiding Expr Value
open ResolvedCore.Semantic

/-- A bounded executor supplied by the enclosing statement compiler. -/
abbrev Runner (n : Nat) :=
  Context n → Frame n → List Behavior.Statement → Result (Frame n)

/-- Write one selected interval, preserving other possible index values. -/
private def storeLocal (ctx : Context n) (locals : Locals n) (item : Selection n)
    (value : List (Formula n)) : Result (Locals n) := do
  let (enable,target) := item
  let d := ctx.checked.design
  let r ← localRegion ctx.encoding d ctx.owner ctx.shapes d.limits.maxDepth target
  let some test := enable | return ← replaceLocal locals r value target.origin
  let slots := (locals.lookup r.id).getD (List.replicate r.width none)
  let old := (slots.drop r.start).take r.size
  unless old.length == value.length do fail "indexed variable width mismatch" target.origin
  let data := old.zipWith (fun bit x => bit.map (Formula.choose test x)) value
  let next := slots.take r.start ++ data ++ slots.drop (r.start + r.size)
  return (r.id,next) :: locals.filter (·.1 != r.id)

/-- Evaluate the index before the write, including when it reads the variable. -/
def setVariable (ctx : Context n) (locals : Locals n) (e : Expr)
    (value : List (Formula n)) (before : Option (Locals n) := none) : Result (Locals n) := do
  let d := ctx.checked.design
  let target := instantiate d ctx.params e
  let rows ← selections ctx (fun i => ctx.bits i (before.getD locals)) d.limits.maxDepth target
  rows.foldlM (fun acc item => storeLocal ctx acc item value) locals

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
actuals. Variable outputs are converted only when the call returns. -/
private def bind (ctx : Context n) (call : Call) (args : List Expr)
    (values : List (Option (List (Formula n)))) : Result (Context n × Locals n) := do
  let mut sub := {ctx with active := call.id :: ctx.active, params := [], shapes := [], targets := []}
  let mut locals := []
  for f in call.formals, arg in args, value in values do
    let some id := f.declaration | fail "missing body formal" arg.origin
    if arg.copyOut.isSome && f.class_ != .variable then fail "expected variable conversion" arg.origin
    let shape ← formalShape ctx f arg
    sub := {sub with shapes := (id,shape) :: sub.shapes}
    let width := encodedSize ctx.checked.design.program.behavior.library ctx.encoding 1024 shape
    let slots := (value.map (·.map some)).getD (List.replicate width none)
    unless slots.length == width do fail "formal parameter width mismatch" arg.origin
    locals := (id,slots) :: locals
    if f.class_ == .signal && f.mode != .in_ then
      let selected ← Concurrent.selectParameter ctx.checked.design ctx.owner arg ctx.targets
      sub := {sub with targets := (id,{selected with subtype := shape}) :: sub.targets}
  return (sub, ← initializeLocals sub call locals)

/-- Evaluate a pure function in its own activation. -/
def invokeFunction (ctx : Context n) (run : Runner n) (id : DeclId) (args : List Expr)
    (values : List (List (Formula n))) (origin : Origin) : Result (List (Formula n)) := do
  let call ← resolve ctx id args origin
  let (sub,locals) ← bind ctx call args (values.map some)
  let frame := (← run sub {locals} call.body.statements).finish
  unless frame.writes.isEmpty do fail "function contains a signal write" origin
  let some result := frame.result | fail "function must return on all paths" origin
  return result

/-- Convert the final formal value inside the callee before assigning the
actual in the saved caller context. -/
private def copyBack (sub : Context n) (frame : Frame n) (f : Formal) (arg : Expr) :
    Result (Expr × List (Formula n)) := do
  let some id := f.declaration | fail "missing output variable" arg.origin
  let some slots := frame.locals.lookup id | fail "missing formal slots" arg.origin
  let dest := if f.mode == .out then arg else parameterDestination arg
  let some conv := arg.copyOut | return (dest, ← requireBits slots arg.origin)
  let lib := sub.checked.design.program.behavior.library
  let input : Expr := {type := lib.subtypes[f.subtype.index]!.base, subtype := some f.subtype,
                       term := .reference id, origin := arg.origin}
  let some output := outputConversion? lib conv input dest.type | fail "invalid conversion" arg.origin
  return (dest, ← sub.bits output frame.locals)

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
  let final ← run sub {locals, writes := frame.writes} call.body.statements
  let result : Frame n := {toSnapshot := final.finish}
  let mut updated := frame.locals
  for f in call.formals, arg in args do
    if f.class_ != .variable || f.mode == .in_ then continue
    let (dest,bits) ← copyBack sub result f arg
    updated ← setVariable ctx updated dest bits (some frame.locals)
  return {frame with writes := result.writes, locals := updated}

end LeanVHDL.CircuitIR.Netlist.Lowering
