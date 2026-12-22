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
  | suspended (process : ProcessState)
  /-- The caller continues evaluating its expression in the same delta. -/
  | returned (value : Operand) (locals : Locals)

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

/-- Release owned nested file and protected objects with their containing
frame. Access variables have independent lifetimes and can escape a call. -/
private def releaseOwned : Nat → Locals → Runtime Unit
  | 0, _ => errorAt {} .invalidCore "cyclic protected storage"
  | fuel + 1, locals => do
    for (_, obj) in locals do
      unless obj.owned do continue
      let .pointer key := obj.value | continue
      if let some fields := (← get).storage.members.get? key then releaseOwned fuel fields
      modify fun state => {state with
        storage.handles := state.storage.handles.erase key
        storage.members := state.storage.members.erase key}

/-- A subprogram's local files close on every return. A borrowed formal
survives the call, as do allocations whose access values escaped it. -/
private def releaseFrame (locals : Locals) (size : Nat) : Runtime Unit := do
  releaseOwned 65 (locals.take (locals.length - size))

/-- Run a process or function until it suspends, returns or exceeds its budget.
A function has no enclosing process loop, so falling off its end is an error. -/
private def execute (process : ProcessState) (snapshot : Snapshot)
    (isFunction : Bool) : Runtime Outcome := do
  let now := snapshot.now.timeFs
  let mut rest := process.rest
  let mut locals := process.locals
  for _ in [: (← get).remaining + 1] do
    locals ← flushLocals locals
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
    | .assign schedule => schedule snapshot locals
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
      locals ← flushLocals locals
      return .suspended {process with rest, locals, sensitivity, condition, wakeAt}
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
        locals := leave (← flushLocals locals) size
        rest := if again then next ++ after else after
    | .call prepare =>
      if (rest.countP fun inst => inst matches .endCall ..) ≥ (← get).limits.maxProcedureDepth then
        errorAt process.origin .executionLimit "procedure call depth exceeded"
      let (enter, body) ← prepare (← get).implicitSignals
      let (frame, outputs) ← enter snapshot locals
      rest := body ++ (.endCall locals.length outputs :: rest)
      locals := frame
    | .endCall size outputs =>
      releaseFrame locals size
      let mut caller := leave locals size
      for output in outputs do
        let some value := locals.lookup output.formal
          | errorAt process.origin .invalidCore "unbound output parameter"
        let result ← if let some convert := output.convert then do
          let frame := (output.formal, value) :: caller
          let converted ← convert snapshot frame
          caller := (← flushLocals frame).drop 1
          pure converted
        else pure value.value
        caller ← output.write result caller
      locals := caller
    | .return_ none =>
      rest := rest.dropWhile fun
        | .endCall .. => false
        | _ => true
      if rest.isEmpty then errorAt process.origin .invalidCore "missing procedure continuation"
    | .return_ (some read) =>
      let value ← read snapshot locals
      return .returned value (← flushLocals locals)
  errorAt process.origin .executionLimit s!"instruction limit reached at {now} fs"

/-- Give each invocation its own parameters and local declarations. Discard
those on return, retaining writes to captured variables in the caller. -/
def runFunction (enter : EnterFrame) (body : List Instruction) (origin : Origin) : ReadOperand :=
  fun snapshot caller => do
    let depth := (← get).depth
    if depth ≥ (← get).limits.maxFunctionDepth then errorAt origin .executionLimit "function call depth exceeded"
    modify fun state => {state with depth := depth + 1}
    let original := caller
    let caller ← flushLocals caller
    let (locals, _) ← enter snapshot caller
    let .returned value final ← execute {origin, body, rest := body, locals} snapshot true
      | errorAt origin .invalidCore "function suspended without returning"
    releaseFrame final caller.length
    let enclosing := leave final caller.length
    let changed := (original.zip enclosing).any fun (old, new) => old.2.value != new.2.value
    modify fun state => {state with depth, effects := if changed then some enclosing else none}
    return value

/-- Run one process activation. A zero timeout suspends until the next delta. -/
def ProcessState.resume (process : ProcessState) (snapshot : Snapshot)
    : Runtime ProcessState := do
  let .suspended next ← execute process snapshot false
    | errorAt process.origin .invalidCore "process returned a function value"
  return next

end LeanVHDL.Simulation
