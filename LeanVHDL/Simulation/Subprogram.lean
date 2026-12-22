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

/-- A value formal retains its input reader, destination capture and optional
outward conversion. Signal and object aliases never enter this path. -/
private abbrev Parameter := Concurrent.SubtypeInstance × ReadOperand × Option Target × Option ReadValue

/-- Bind an input expression or the initial value of an OUT formal. -/
private def valueParameter (compile : CompileOperand) (ctx : Context) (formal : Formal)
    (actual : Expr) (key : DeclId) (origin : Origin) : Compile Parameter := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let read := contents compile
  let subtype ← Concurrent.specialize design ctx.owner formal.subtype
  let input ← if formal.mode == .out then do
      let actualBounds ← if actual.term matches .aggregate _ then do
          let sid := actual.subtype.getD formal.subtype
          let inferred ← Concurrent.specialize design ctx.owner sid
          pure (fun _ _ => pure inferred.indices)
        else targetIndices read ctx (actualName actual)
      pure fun snapshot locals => do
        let concrete ← withBounds subtype (← actualBounds snapshot locals) origin
        let load ← defaultRead ctx concrete origin
        return ({value := ← load snapshot locals, indices := concrete.indices} : Operand)
    else compile ctx actual
  let destination := if formal.mode == .out then actual else parameterDestination actual
  let convert ← actual.copyOut.mapM fun id => do
    let operand : Expr := {type := subtype.type.template, subtype := some formal.subtype, term := .reference key, origin}
    let some outward := outputConversion? library id operand destination.type
      | errorAt origin .invalidCore "invalid output conversion"
    read {ctx with objects := (key, subtype) :: ctx.objects} outward
  let output ← if formal.mode == .in_ then pure none
    else if actual.term matches .aggregate _ then do
      let targets ← (Behavior.destinations actual).mapM (variableTarget read ctx)
      pure (some fun snapshot locals => do
        let writers ← targets.mapM (· snapshot locals)
        return fun value caller => do
          let parts ← distribute library actual value
          let mut updated := caller
          for write in writers, part in parts do updated ← write part updated
          return updated)
    else some <$> variableTarget read ctx destination
  return (subtype, input, output, convert)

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
      if formal.mode == .in_ && isImplicitSignal actual then
        nested := {nested with inputs := (key, ← observe ctx 1024 actual) :: nested.inputs}
      else
        let view ← Concurrent.selectParameter design ctx.owner actual ctx.aliases
        let parameter ← view.parameter design ctx.owner formal.subtype actual.origin
        nested := {nested with aliases := (key, parameter) :: nested.aliases}
      continue
    unless [.constant, .variable].contains formal.class_ do
      errorAt origin .unsupported "expected a constant, signal or variable parameter"
    let (subtype, input, output, convert) ← valueParameter compile ctx formal actual key origin
    parameters := parameters.push (key, subtype, input, output, convert)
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
    for (key, subtype, input, output, convert) in parameters do
      let value ← input snapshot caller
      let concrete ← withBounds subtype value.indices origin
      checkValue ctx concrete origin value.value
      locals := (key, {value with indices := concrete.indices}) :: locals
      if let some target := output then
        outputs := {formal := key, write := ← target snapshot caller, convert : CopyBack} :: outputs
    return (← enterLocals snapshot (← flushLocals locals), outputs.reverse)
  return {context := frame, enter, body}

end LeanVHDL.Simulation.Compiler
