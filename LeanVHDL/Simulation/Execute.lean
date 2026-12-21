/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Basic

/-!
# Sequential execution of processes and subprograms

A process runs until it reaches a wait. Its remaining instructions hold the
continuation of each enclosing branch, loop and procedure. Resumption uses
the latest signal snapshot and the local values saved at the wait.
Functions execute the same instructions synchronously and return a value
without consuming simulation time.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value
open ResolvedCore.Semantic

/-- Move a loop parameter by one position in its declared direction. The caller
only advances when at least one further iteration lies in the range. -/
private def advance (v : Value) (direction : Direction) : Value :=
  match v with
  | .enumeration n => .enumeration (if direction == .to then n + 1 else n - 1)
  | .number n => .number (if direction == .to then n + 1 else n - 1)
  | _ => v

/-- Remove only bindings introduced by the scope being left. Earlier assignments
to outer variables remain visible even after an early return or labelled exit. -/
private def leave (locals : Locals) (outerSize : Nat) : Locals :=
  locals.drop (locals.length - outerSize)

/-- A wait saves an entire process continuation. A function ends with a value. -/
private inductive Outcome where
  /-- The next activation resumes after the wait. -/
  | suspended (process : ProcessState) (pending : Pending)
  /-- The caller continues evaluating its expression in the same delta. -/
  | returned (value : Operand)

/-- STRING elements use the predefined CHARACTER enumeration positions. -/
private def messageText (value : Value) (origin : Origin) : Result String := do
  let .array chars := value | errorAt origin .typeMismatch "expected a STRING report"
  let mut text := ""
  for item in chars do
    let .enumeration n := item | errorAt origin .typeMismatch "expected a CHARACTER"
    if n ≥ 256 then errorAt origin .invalidLiteral "invalid CHARACTER in report"
    text := text.push (Char.ofNat n)
  return text

/-- Decode the checked SEVERITY_LEVEL enumeration without using its spelling. -/
private def level (value : Value) (origin : Origin) : Result Severity := do
  match value with
  | .enumeration 0 => return .note
  | .enumeration 1 => return .warning
  | .enumeration 2 => return .error
  | .enumeration 3 => return .failure
  | _ => errorAt origin .typeMismatch "expected SEVERITY_LEVEL"

/-- Record a VHDL message and enforce the configured severity policy for
both user statements and checks performed by predefined procedures. -/
def recordMessage (instant : Instant) (kind : MessageKind) (severity : Severity)
    (text : String) (origin : Origin) : Runtime Unit := do
  let state ← get
  let entry : Message := {
    instant, kind, severity, text, origin
    process := state.process, path := state.path }
  set {state with messages := state.messages.push entry}
  if state.stopSeverity.any (fun cutoff => compare severity cutoff != .lt) then
    throw Completion.severityLimit

/-- A successful assertion skips both optional expressions. Record a stop
before unwinding so that even a failure inside a function reaches the trace. -/
private def emit (snapshot : Snapshot) (locals : Locals)
    (condition message severity : Option ReadValue) (origin : Origin) : Runtime Unit := do
  if let some test := condition then
    if (← test snapshot locals) == boolValue true then return
  let kind : MessageKind := if condition.isSome then .assertion else .report
  let text ← match message with
    | some read => do liftM <| messageText (← read snapshot locals) origin
    | none => pure "Assertion violation"
  let severity ← match severity with
    | some read => do liftM <| level (← read snapshot locals) origin
    | none => pure (if kind == .assertion then Severity.error else Severity.note)
  recordMessage snapshot.now kind severity text origin

/-- Run a process or function until it suspends, returns or exceeds its budget.
A function has no enclosing process loop, so falling off its end is an error. -/
private def execute (process : ProcessState) (snapshot : Snapshot) (scheduled : Pending)
    (isFunction : Bool) : Runtime Outcome := do
  let now := snapshot.now.timeFs
  let mut rest := process.rest
  let mut locals := process.locals
  let mut pending := scheduled
  for _ in [: (← get).remaining + 1] do
    if rest.isEmpty then
      if isFunction then
        errorAt process.origin .missingReturn "function completed without returning a value"
      rest := process.body
    let inst :: tail := rest | break
    let remaining := (← get).remaining
    if remaining == 0 then break
    modify fun state => {state with remaining := remaining - 1}
    rest := tail
    match inst with
    | .terminate action argument origin =>
      let status ← argument.mapM fun read => do
        let .number n ← read snapshot locals
          | errorAt origin .typeMismatch "STD.ENV status must be an integer"
        unless n.den == 1 do errorAt origin .typeMismatch "nonintegral STD.ENV status"
        return n.num
      let activation ← get
      let request : ExitRequest := {
        status, instant := snapshot.now, process := activation.process
        path := activation.path, origin }
      match action with
      | .stop => throw (Completion.stopped request)
      | .finish => throw (Completion.finished request)
    | .emit condition message severity origin =>
      emit snapshot locals condition message severity origin
    | .assign schedule =>
      if isFunction then errorAt process.origin .unsupported "signal assignment in a function"
      pending ← schedule snapshot locals pending
    | .store update => locals ← update snapshot locals
    | .branch test yes no =>
      let chosen := if (← test snapshot locals) == boolValue true then yes else no
      rest := chosen ++ rest
    | .caseOf selector arms origin =>
      let value ← selector snapshot locals
      let some (_, chosen) := arms.find? (fun arm => arm.1 value)
        | errorAt origin .invalidCore "case selector has no matching alternative"
      rest := chosen ++ rest
    | .suspend sensitivity condition duration =>
      if isFunction then errorAt process.origin .invalidCore "function attempted to suspend"
      let wakeAt ← duration.mapM fun read => do return now + (← read snapshot locals)
      return .suspended {process with rest, locals, sensitivity, condition, wakeAt} pending
    | .forLoop scope id bounds body =>
      let range ← bounds snapshot locals
      let some count := range.length
        | errorAt process.origin .typeMismatch "expected discrete loop bounds"
      if count > 0 then
        rest := .iteration scope id range.left range.direction count body :: rest
    | .iteration scope id value dir count body =>
      let again := if count > 1 then
          [Instruction.iteration scope id (advance value dir) dir (count - 1) body]
        else []
      rest := body ++ (.endLoop scope locals.length again :: rest)
      locals := (id, {value}) :: locals
    | .repeatLoop scope test body =>
      if (← test.mapM (· snapshot locals)).getD (boolValue true) == boolValue true then
        rest := body ++ (.endLoop scope locals.length [inst] :: rest)
    | .endLoop _ size again =>
      locals := leave locals size
      rest := again ++ rest
    | .transfer scope again condition =>
      if (← condition.mapM (· snapshot locals)).getD (boolValue true) == boolValue true then
        let .endLoop _ size next :: after := rest.dropWhile (fun
          | .endLoop id .. => id != scope
          | _ => true)
          | errorAt process.origin .invalidCore "missing loop continuation"
        locals := leave locals size
        rest := if again then next ++ after else after
    | .call enter body =>
      let (frame, outputs) ← enter snapshot locals
      rest := body ++ (.endCall locals.length outputs :: rest)
      locals := frame
    | .endCall size outputs =>
      let mut caller := leave locals size
      for (id, write) in outputs do
        let some value := locals.lookup id
          | errorAt process.origin .invalidCore "unbound output parameter"
        caller ← write value.value caller
      locals := caller
    | .return_ none =>
      rest := rest.dropWhile fun
        | .endCall .. => false
        | _ => true
      if rest.isEmpty then errorAt process.origin .invalidCore "missing procedure continuation"
    | .return_ (some read) => return .returned (← read snapshot locals)
  errorAt process.origin .executionLimit s!"instruction limit reached at {now} fs"

/-- Execute a pure function in its own local frame with the caller's remaining budget. -/
def runFunction (enter : EnterFrame) (body : List Instruction) (origin : Origin) : ReadOperand :=
  fun snapshot caller => do
    let (locals, _) ← enter snapshot caller
    let .returned value ← execute {origin, body, rest := body, locals} snapshot {} true
      | errorAt origin .invalidCore "function suspended without returning"
    return value

/-- Run one process activation. A zero timeout suspends until the next delta. -/
def ProcessState.resume (process : ProcessState) (snapshot : Snapshot)
    (scheduled : Pending) : Runtime (ProcessState × Pending) := do
  let .suspended next pending ← execute process snapshot scheduled false
    | errorAt process.origin .invalidCore "process returned a function value"
  return (next, pending)

end LeanVHDL.Simulation
