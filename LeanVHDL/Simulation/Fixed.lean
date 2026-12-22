/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.TextIO.Compile

/-!
# Fixed-point and floating-point procedures in a simulation process

ADD_CARRY and BREAK_NUMBER return several values. TEXTIO reads and
writes a field using the actual range of the numeric operand. Each operation captures
the caller's variable destinations before committing its outputs.
-/

namespace LeanVHDL.Simulation.Compiler

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Load the actual word and range, including the result of a nested call. -/
private def readWord (compile : CompileOperand) (ctx : Context) (arg : Expr) :
    Compile (Snapshot → Locals → Runtime Fixed.Word) := do
  let library := ctx.kernel.design.program.behavior.library
  let load ← compile ctx arg
  return fun snapshot locals => do
    let value ← load snapshot locals
    let input ← Concurrent.arithmeticInput library arg.type value.value value.indices arg.origin
    match input.word with
    | .ok word => return word
    | .error message => errorAt arg.origin .typeMismatch message

/-- Produce a sum at the common quantum and a separate high bit. -/
private def carryInstruction (compile : CompileOperand) (ctx : Context) (args : List Expr)
    (origin : Origin) : Compile Instruction := do
  let [l, r, c, sum, carry] := args | errorAt origin .invalidCore "invalid ADD_CARRY call"
  let read := contents compile
  let a ← readWord compile ctx l
  let b ← readWord compile ctx r
  let load ← read ctx c
  let target ← variableTarget read ctx sum
  let output ← variableTarget read ctx carry
  let some signed := Fixed.signed? ctx.kernel.design.program.behavior.library l.type
    | errorAt l.origin .invalidCore "expected a fixed-point operand"
  return .store fun snapshot locals => do
    let lhs ← a snapshot locals
    let rhs ← b snapshot locals
    let input ← load snapshot locals
    let setSum ← target snapshot locals
    let setCarry ← output snapshot locals
    match Fixed.addCarry signed lhs rhs input with
    | .error message => errorAt origin .invalidLiteral message
    | .ok (result, high) =>
      let updated ← setSum (.array result.bits) (← flushLocals locals)
      liftM (setCarry high updated)

/-- Split the stored exponent and significand using the package's
one-less exponent convention. Both fraction overloads write the same bits. -/
private def breakInstruction (compile : CompileOperand) (ctx : Context) (args : List Expr)
    (origin : Origin) (quiet : Bool) : Compile Instruction := do
  let [x,d,c,m,e,s] := args | errorAt origin .invalidCore "invalid BREAK_NUMBER call"
  let read := contents compile
  let word ← readWord compile ctx x
  let denorm ← read ctx d
  let check ← read ctx c
  let fraction ← variableTarget read ctx m
  let exponent ← variableTarget read ctx e
  let sign ← variableTarget read ctx s
  return .store fun snapshot locals => do
    let w ← word snapshot locals
    let p : Floating.Policy := {
      denorm := (← denorm snapshot locals) == boolValue true
      check := (← check snapshot locals) == boolValue true}
    let n ← match Floating.decode w p with
      | .ok value => pure value
      | .error msg => errorAt origin .invalidLiteral msg
    let bad := n.nan || n.cls == .isX
    let subnormal := n.cls == .negDenormal || n.cls == .posDenormal
    let implicitBit := !n.zero && !(p.denorm && subnormal)
    let f := w.format
    let exp := if bad then -1 else if n.inf then Floating.bias f
      else if subnormal && !p.denorm then -Floating.bias f - 1
      else Floating.binade f n - 1
    let bits := Fixed.bit (if implicitBit then .one else .zero) :: w.bits.drop (1 + f.hi.toNat)
    let level := match Numeric.decode false (w.bits.take 1) with
      | some v => Fixed.bit (if v == 1 then .one else .zero)
      | none => Fixed.bit .x
    if bad && !quiet then
      recordMessage snapshot.now .assertion .warning
        ":ieee:float_generic_pkg:BREAK_NUMBER: Meta state detected in fp_break_number process" origin
    let setFrac ← fraction snapshot locals
    let setExp ← exponent snapshot locals
    let setSign ← sign snapshot locals
    let updated ← setFrac (.array bits) (← flushLocals locals)
    let updated ← setExp (.array (Numeric.encode f.hi.toNat exp)) updated
    liftM (setSign level updated)

/-- Read fixed-point fields with package-specific diagnostics. Fractional
truncation is a warning on success. Invalid sign padding fails the read. -/
private def readFixed (name : String) (signed quiet : Bool) (f : Fixed.Format) (text : String)
    (now : Instant) (origin : Origin) : Runtime (Floating.ReadResult × MessageKind) := do
  let field := Fixed.readField name signed f text
  let kind := if signed then "sfixed" else "ufixed"
  if let some error := field.error then
    let (assertion, message) := error.diagnostic name kind
    return (⟨none, field.rest, some message⟩, if assertion then .assertion else .report)
  let msg := s!":ieee:fixed_generic_pkg:{name.toUpper}({kind}): Vector truncated"
  if field.truncated && field.word.isSome && !quiet then
    recordMessage now .assertion .warning msg origin
  let diagnostic := if field.truncated && field.word.isNone then some (msg ++ ".") else none
  return (⟨field.word, field.rest, diagnostic⟩, .report)

/-- Format an aligned field or consume its digits from a LINE. An invalid
read returns GOOD = false when provided, otherwise it reports an error. -/
def arithmeticProcedure (compile : CompileOperand) (ctx : Context) (id : DeclId) (name : String)
    (args : List Expr)
    (origin : Origin) : Compile Instruction := do
  if name == "break_number" then
    let design := ctx.kernel.design
    let some settings := Floating.settings design.program.behavior.library id
      | errorAt origin .invalidCore "missing FLOAT_GENERIC_PKG settings"
    let constants ← liftM (settings.mapM (Concurrent.evaluate design ctx.owner))
    let .ok policy := Floating.policy constants | errorAt origin .invalidCore "invalid floating-point settings"
    return ← breakInstruction compile ctx args origin policy.quiet
  if name == "add_carry" then return ← carryInstruction compile ctx args origin
  let line :: value :: more := args | errorAt origin .invalidCore "missing numeric I/O operands"
  let read := contents compile
  let library := ctx.kernel.design.program.behavior.library
  let floating := Floating.isFloat library value.type
  let signed := (Fixed.signed? library value.type).getD false
  let target ← variableTarget read ctx line
  let source ← read ctx line
  let word ← readWord compile ctx value
  if name.endsWith "write" then
    let params ← more.mapM (read ctx)
    return .store fun snapshot locals => do
      let write ← target snapshot locals
      let old ← source snapshot locals
      let text ← TextIO.readLineValue old origin
      let field ← word snapshot locals
      let [side, width] ← params.mapM (· snapshot locals)
        | errorAt origin .invalidCore "missing WRITE parameters"
      let limit := (← get).storage.maxLength - text.length
      let formattedWord := if floating then Floating.formatText name field else Fixed.formatText name signed field
      let raw ← match formattedWord with
        | .ok data => pure data
        | .error e => errorAt origin .invalidLiteral e
      let formatted ← TextIO.justify raw side width limit origin
      write (← TextIO.replaceLine old (text ++ formatted) origin) (← flushLocals locals)
  unless name.endsWith "read" do errorAt origin .unsupported s!"unknown numeric procedure {name}"
  let dest ← variableTarget read ctx value
  let status ← more.head?.mapM (variableTarget read ctx)
  let quiet ← if floating || status.isSome || name == "read" then pure true else do
    let some settings := Fixed.settings library id | errorAt origin .invalidCore "missing fixed-point settings"
    let constants ← liftM (settings.mapM (Concurrent.evaluate ctx.kernel.design ctx.owner))
    let .ok policy := Fixed.policy constants | errorAt origin .invalidCore "invalid fixed-point settings"
    pure policy.quiet
  return .store fun snapshot locals => do
    let setLine ← target snapshot locals
    let setValue ← dest snapshot locals
    let setGood ← status.mapM (· snapshot locals)
    let old ← source snapshot locals
    let text ← TextIO.readLineValue old origin
    let f := (← word snapshot locals).format
    let (field, kind) ← if floating then pure (Floating.readField name f text, MessageKind.report)
      else readFixed name signed quiet f text snapshot.now origin
    let result := field.word
    let bits := (result.map (·.bits)).getD (List.replicate f.width (Fixed.bit .u))
    let updated ← setValue (.array bits) (← flushLocals locals)
    let updated ← setLine (← TextIO.replaceLine old field.rest origin true) updated
    if let some set := setGood then return ← set (boolValue result.isSome) updated
    if result.isNone then
      let message := field.diagnostic.getD s!"{name.toUpper} failed to read a numeric value"
      recordMessage snapshot.now kind .error message origin
    return updated

end LeanVHDL.Simulation.Compiler
