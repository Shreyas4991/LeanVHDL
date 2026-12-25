/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Objects

/-!
# Subprogram call frames

A call evaluates value parameters in the caller, captures destinations
for copy-back and borrows file, signal and protected object identities.
It initializes private declarations only after binding the parameters.
-/

namespace LeanVHDL.Simulation.Compiler

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- The body, types and parameter bindings for a single call site. -/
structure Subprogram where
  /-- Lexical context used to compile statements in the body. -/
  context : Context
  /-- Actuals and declarations evaluated afresh at each call. -/
  enter : EnterFrame
  /-- Body resolved through the subprogram declaration or its completion. -/
  body : Behavior.Body

/-- Read a subtype's default value when a declaration has no initializer. -/
private def defaultRead (ctx : Context) (subtype : Concurrent.SubtypeInstance)
    (origin : Origin) : Result ReadValue := do
  let some value ← Concurrent.initialDefault ctx.kernel.design ctx.owner subtype
    | errorAt origin .unsupported "local object requires definite bounds or an initializer"
  return fun _ _ => pure value

/-- One call-entry action supplies the initial operand and, for a writable
actual, the writer bound to the same selection. -/
private abbrev ArgumentReader := Snapshot → Locals → Runtime (Operand × Option WriteValue)

/-- A value parameter combines the formal subtype, call-entry action and
optional outward conversion. File and signal aliases use separate bindings. -/
private abbrev Parameter := Concurrent.SubtypeInstance × ArgumentReader × Option ReadValue

/-- An aggregate target has a different writer for each associated part.
Capture all of them before entering the procedure. -/
private def aggregateParameter (compile : CompileOperand) (ctx : Context) (actual : Expr)
    (subtype : Concurrent.SubtypeInstance) (mode : PortMode) : Compile ArgumentReader := do
  let design := ctx.kernel.design
  let targets ← (Behavior.destinations actual).mapM (variableTarget (contents compile) ctx)
  let input ← if mode == .out then do
      let shape ← Concurrent.specialize design ctx.owner (actual.subtype.getD subtype.template)
      let concrete := subtype.fromActual shape
      let load ← defaultRead ctx concrete actual.origin
      pure fun snapshot locals => do return Operand.ofSubtype (← load snapshot locals) concrete
    else compile ctx actual
  return fun snapshot locals => do
    let value ← input snapshot locals
    let writers ← targets.mapM (· snapshot locals)
    return (value, some fun result caller => do
      let parts ← distribute design.program.behavior.library actual result
      let mut updated := caller
      for write in writers, part in parts do updated ← write part updated
      return updated)

/-- Evaluate an inward conversion on the captured input. The formal's
slot is temporary here, so neither the conversion nor later copy-back
must reevaluate a potentially impure index expression in the caller. -/
private def inwardConversion (compile : CompileOperand) (ctx : Context) (actual destination : Expr)
    (key : DeclId) : Compile ReadOperand := do
  let conversion := actualName actual
  let input := {destination with term := Term.reference key}
  let term ← match conversion.term with
    | .convert target _ => pure (Term.convert target input)
    | .call callee [_] => pure (Term.call callee [input])
    | _ => errorAt actual.origin .invalidCore "expected an inward conversion"
  let library := ctx.kernel.design.program.behavior.library
  let sid := library.types[destination.type.index]!.firstSubtype
  let template ← Concurrent.specialize ctx.kernel.design ctx.owner sid
  compile {ctx with objects := (key, template) :: ctx.objects} {conversion with term}

/-- An OUT formal starts at its default, without reading the actual. An
INOUT formal reads the very same selection that will receive copy-back. -/
private def argumentReader (compile : CompileOperand) (ctx : Context) (actual destination : Expr)
    (subtype : Concurrent.SubtypeInstance) (mode : PortMode) (key : DeclId) : Compile ArgumentReader := do
  if mode == .in_ then
    let input ← compile ctx actual
    return fun snapshot locals => do return (← input snapshot locals, none)
  if actual.term matches .aggregate _ then
    return ← aggregateParameter compile ctx actual subtype mode
  let capture ← captureVariable (contents compile) ctx destination
  let inward ← if mode != .out && actual != destination then
      some <$> inwardConversion compile ctx actual destination key else pure none
  return fun snapshot locals => do
    let target ← capture snapshot locals
    let value ← if mode == .out then do
        let concrete := subtype.fromActual target.subtype
        let load ← defaultRead ctx concrete actual.origin
        pure (Operand.ofSubtype (← load snapshot locals) concrete)
      else do
        let obj := Operand.ofSubtype (← target.load) target.subtype
        if let some input := inward then input snapshot ((key, obj) :: locals)
        else pure obj
    return (value, some target.write)

/-- Resolve a value formal and its optional outward conversion. -/
private def valueParameter (compile : CompileOperand) (ctx : Context) (formal : Formal)
    (actual : Expr) (key : DeclId) (origin : Origin) : Compile Parameter := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let subtype ← Concurrent.specialize design ctx.owner formal.subtype
  let destination := if formal.mode == .out then actual else parameterDestination actual
  let input ← argumentReader compile ctx actual destination subtype formal.mode key
  let convert ← actual.copyOut.mapM fun id => do
    let operand : Expr := {type := subtype.type.template, subtype := some formal.subtype, term := .reference key, origin}
    let some outward := outputConversion? library id operand destination.type
      | errorAt origin .invalidCore "invalid output conversion"
    contents compile {ctx with objects := (key, subtype) :: ctx.objects} outward
  return (subtype, input, convert)

/-- Relabel the live slots of a delayed composite with the bounds of
the signal formal. An open formal inherits its actual's constraints. -/
private def observationParameter (design : Concurrent.Design) (owner : InstanceId)
    (sid : SubtypeId) (source : Observation) (origin : Origin) : Result Observation := do
  let some shape := source.shape | return source
  let formal ← Concurrent.specialize design owner sid (some shape)
  unless Concurrent.compatible 1024 formal shape do
    errorAt origin .typeMismatch "signal parameter dimensions do not match the actual"
  return {source with shape := some formal}

/-- Resolve all actuals in the caller. Only the body sees the resulting
bindings. A file or protected parameter captures identity on entry. -/
private def bindParameters (compile : CompileOperand) (ctx context : Context)
    (signature : Callable) (args : List Expr) (origin : Origin) :
    Compile (Context × Array (DeclId × Handle) × Array (DeclId × Parameter)) := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let mut nested := context
  let mut borrowed : Array (DeclId × Handle) := #[]
  let mut parameters := #[]
  for formal in signature.parameters, actual in args do
    let some key := formal.declaration | errorAt origin .invalidCore "unnamed subprogram formal"
    let type := library.subtypes[formal.subtype.index]!.base
    if formal.class_ == .file || library.types[type.index]!.shape matches .protected_ .. then
      borrowed := borrowed.push (key, ← fileHandle ctx actual)
      nested := {nested with handles := (key, frameHandle key origin) :: nested.handles}
      continue
    if formal.class_ == .signal then
      if formal.mode == .in_ && ctx.usesObservation actual then
        let observation ← observe ctx 1024 actual
        let input ← observationParameter design ctx.owner formal.subtype observation actual.origin
        nested := {nested with inputs := (key, input) :: nested.inputs}
      else
        let view ← Concurrent.selectParameter design ctx.owner actual ctx.aliases
        let parameter ← view.parameter design ctx.owner formal.subtype actual.origin
        nested := {nested with aliases := (key, parameter) :: nested.aliases}
      continue
    unless [.constant, .variable].contains formal.class_ do
      errorAt origin .unsupported "expected a constant, signal or variable parameter"
    let (subtype, input, convert) ← valueParameter compile ctx formal actual key origin
    parameters := parameters.push (key, subtype, input, convert)
    nested := {nested with objects := (key, subtype) :: nested.objects}
  return (nested, borrowed, parameters)

/-- Resolve parameters against the body declaration, which can differ from
the public specification in an imported package. Constant and variable inputs
are captured in the caller, while signal parameters retain their identities. -/
def subprogram (compile : CompileOperand) (ctx : Context) (id : DeclId) (args : List Expr)
    (origin : Origin) (receiver : Option DeclId := none) : Compile Subprogram := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let some body := design.program.behavior.bodyFor? id
    | errorAt origin .unsupported "subprogram body is unavailable during simulation"
  let .subprogram owner := body.owner | errorAt origin .invalidCore "expected a subprogram body"
  let .callable signature ← Behavior.binding library owner
    | errorAt origin .invalidCore "missing subprogram signature"
  unless signature.parameters.length == args.length do
    errorAt origin .invalidCore "subprogram argument count mismatch"
  let context ← methodContext ctx receiver origin
  let (nested, borrowed, parameters) ← bindParameters compile ctx {context with calls := owner :: ctx.calls}
    signature args origin
  let (frame, enterLocals) ← declarations compile nested 64 body.scope
  let enter : EnterFrame := fun snapshot caller => do
    let mut locals := caller
    let mut outputs := []
    for (key, handle) in borrowed do
      locals := (key, {value := .pointer (← handle caller)}) :: locals
    for (key, subtype, input, convert) in parameters do
      let (value, output) ← input snapshot caller
      let concrete ← bindOperand subtype value origin
      checkValue ctx concrete origin value.value
      locals := (key, Operand.ofSubtype value.value concrete) :: locals
      if let some write := output then
        outputs := {formal := key, write, convert : CopyBack} :: outputs
    return (← enterLocals snapshot (← flushLocals locals), outputs.reverse)
  return {context := frame, enter, body}

end LeanVHDL.Simulation.Compiler
