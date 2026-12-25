/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.API
import LeanVHDL.Time
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
# Simulation state and traces

A simulation starts with the effective values of the elaborated signals. The trace
records subsequent changes in simulation order. The scheduler keeps driver transactions
separate from the values that processes can currently observe.

Object, driver and process IDs refer to the checked hierarchy supplied by the caller.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- The levels of STD.STANDARD.SEVERITY_LEVEL in declaration order. -/
inductive Severity where
  /-- Informational output, the default for a report statement. -/
  | note
  /-- A condition worth investigating. -/
  | warning
  /-- A test error, the default for a failed assertion. -/
  | error
  /-- A serious error that stops simulation under the default policy. -/
  | failure
  deriving Repr, BEq, Ord, Inhabited

instance : ToString Severity where
  toString
    | .note => "note"
    | .warning => "warning"
    | .error => "error"
    | .failure => "failure"

/-- Named external files for one run. Each entry holds VHDL values in
transfer order. A TEXT element is one STRING without a line separator. -/
abbrev Files := FileInputs.Records

/-- Resource bounds and diagnostic policy for one simulation run. -/
structure Limits where
  /-- Maximum number of update cycles at one physical time. Initialization costs zero. -/
  maxDeltas : Nat := 1000
  /-- Inclusive physical stop time in femtoseconds. All deltas at the bound run. -/
  untilFs : Option Nat := none
  /-- Maximum total update cycles, including physical time advances. -/
  maxSteps : Nat := 10000
  /-- Maximum instructions a process may execute without suspending. -/
  maxStatements : Nat := 10000
  /-- Maximum number of nested function invocations in one expression. -/
  maxFunctionDepth : Nat := 64
  /-- Maximum number of procedure frames, including suspended callers. -/
  maxProcedureDepth : Nat := 256
  /-- Stop immediately at this severity or higher. `none` records all messages and continues. -/
  stopSeverity : Option Severity := some .failure
  /-- Records presented to STD.TEXTIO.INPUT in order, without newline separators. -/
  inputLines : List String := []
  /-- Initial external files. Opening a name never grants host filesystem access. -/
  files : Files := []
  /-- Maximum characters per TEXTIO record, including field padding. -/
  maxLineLength : Nat := 1048576
  /-- Suppress hierarchical names when evaluating protected source. -/
  redactPaths : Bool := false
  deriving Repr, Inhabited

/-- Use the same records for declarations and processes. -/
def Limits.fileInputs (limits : Limits) : FileInputs :=
  {files := limits.files, inputLines := limits.inputLines}

/-- Run through the given inclusive stop time using the default safety bounds.
For example, `Limits.untilTime (.of 100 .ns)` runs through 100 ns. -/
def Limits.untilTime (stop : Duration) : Limits :=
  {untilFs := some stop.timeFs}

/-- Declared indices of a bit or logic vector. Samples follow declaration order,
so the leftmost character always belongs to `left`, even for ascending ranges. -/
structure VectorRange where
  /-- Index of the first element in a nonempty vector. -/
  left : Int
  /-- Index of the last element in a nonempty vector. -/
  right : Int
  /-- True for `to`, false for `downto`. Endpoints alone cannot identify null ranges. -/
  ascending : Bool
  deriving Repr, BEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- Number of elements, including both endpoints unless the range is null. -/
def VectorRange.width (r : VectorRange) : Nat :=
  (if r.ascending then r.right - r.left + 1 else r.left - r.right + 1).toNat

/-- One scalar or vector displayed within a composite waveform. -/
structure SignalPart where
  /-- Field names and declared indices appended to the signal name. -/
  suffix : String
  /-- Positions within the native value, with one flat position per matrix index tuple. -/
  positions : List Nat
  /-- Nominal type of this part, independent of the enclosing object. -/
  type : Concurrent.TypeIdentity
  /-- Literal labels for the scalar or the elements of the displayed bus. -/
  literals : Array String
  /-- Declared endpoints for a bus. Other parts occupy a single scalar slot. -/
  vectorRange : Option VectorRange := none
  deriving Repr, BEq, Inhabited

/-- A trace channel corresponding to one signal or port. -/
structure Signal where
  /-- Instance-specific object ID, also used in events. -/
  object : ObjectId
  /-- Local name from the declaration, shared by every instance. -/
  name : String
  /-- Enumeration labels for a scalar or vector element, empty for numeric types. -/
  literals : Array String
  /-- Instance names from root to owner, preserving dots in extended identifiers. -/
  hierarchy : Array String := #[]
  /-- Elaborated instance path followed by the declared signal name. -/
  path : String
  /-- Nominal type for interpreting numbers and enumeration positions. -/
  type : Concurrent.TypeIdentity
  /-- Declared vector range after elaboration. Scalars have no index range. -/
  vectorRange : Option VectorRange := none
  /-- Display layout for a record or unpacked array. Ordinary scalars
  and logic buses already have a single waveform row. -/
  parts : Option (Array SignalPart) := none
  /-- Effective value before the first process activation. -/
  initial : Value
  /-- Declaration site for navigation and diagnostics. -/
  origin : Origin
  deriving Repr, BEq, Inhabited

/-- A simulation instant. Advancing physical time resets the delta index. -/
structure Instant where
  /-- Exact elapsed time in femtoseconds. -/
  timeFs : Nat := 0
  /-- Zero at initialization and on arrival at a new physical time. -/
  delta : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Physical time of this instant, independent of its delta index. -/
def Instant.time (instant : Instant) : Duration := ⟨instant.timeFs⟩

/-- The statement that emitted a simulation message. Successful assertions are silent. -/
inductive MessageKind where
  /-- An unconditional VHDL report. -/
  | report
  /-- An assertion whose condition evaluated to false. -/
  | assertion
  deriving Repr, BEq, Inhabited

instance : ToString MessageKind where
  toString
    | .report => "report"
    | .assertion => "assertion"

/-- An observation made while executing a VHDL statement. The process identifies
the caller even when the statement belongs to an imported subprogram. -/
structure Message where
  /-- Exact physical time and delta at which the message was emitted. -/
  instant : Instant
  /-- Distinguishes unconditional reports from failed assertions. -/
  kind : MessageKind
  /-- The evaluated severity or the statement's default. -/
  severity : Severity
  /-- The evaluated VHDL string, without simulator formatting. -/
  text : String
  /-- Calling process. Initializers and signal resolution run without one. -/
  process : Option ProcessId
  /-- Instance or package path, including the calling process when present. -/
  path : String
  /-- Source index and byte span of the emitting statement. -/
  origin : Origin
  deriving Repr, BEq, Inhabited

/-- An explicit request to end a simulation run. The caller and the site
of the STD.ENV call may belong to different design units. -/
structure ExitRequest where
  /-- The VHDL INTEGER argument. An omitted status is distinct from explicit zero. -/
  status : Option Int
  /-- Time and delta of the call, including calls made during initialization. -/
  instant : Instant
  /-- Identity of the currently executing process. -/
  process : ProcessId
  /-- Instance-qualified process or concurrent statement name. -/
  path : String
  /-- Location of the call in the source design. -/
  origin : Origin
  deriving Repr, BEq, Inhabited

/-- Reason that the trace currently ends at its last instant. -/
inductive Completion where
  /-- Stepping can continue from the current state. -/
  | active
  /-- No transactions or process timeouts remain. -/
  | quiescent
  /-- The next scheduled work lies beyond the requested physical time. -/
  | timeLimit
  /-- A message reached the configured severity threshold. The trace includes it. -/
  | severityLimit
  /-- STD.ENV.STOP returned control to the Lean caller. -/
  | stopped (request : ExitRequest)
  /-- STD.ENV.FINISH completed the run. -/
  | finished (request : ExitRequest)
  deriving Repr, BEq, Inhabited

/-- An interrupted activation must never run another statement, process or delta. -/
def Completion.interrupted : Completion → Bool
  | .severityLimit | .stopped _ | .finished _ => true
  | .active | .quiescent | .timeLimit => false

/-- Inspect an explicit call independently of which procedure was selected. -/
def Completion.exitRequest? : Completion → Option ExitRequest
  | .stopped request | .finished request => some request
  | _ => none

/-- A change of effective value. A transaction that rewrites the current value
does not produce an event. -/
structure Event where
  /-- Physical time in femtoseconds from the start of simulation. -/
  timeFs : Nat
  /-- Delta index within this time step, starting at zero. -/
  delta : Nat
  /-- Signal whose effective value changed. -/
  object : ObjectId
  /-- Effective value after all driver updates in this cycle. -/
  value : Value
  deriving Repr, BEq, Inhabited

/-- Physical time of this signal change, ready for conversion with `Duration.inUnit`. -/
def Event.time (event : Event) : Duration := ⟨event.timeFs⟩

/-- Initial state and sparse changes, including the final cycle even if it had no events. -/
structure Trace where
  /-- Signals in elaborated object order. -/
  signals : Array Signal
  /-- Changes in chronological order. Events at one time and delta are simultaneous. -/
  events : Array Event := #[]
  /-- Reports and failed assertions in execution order, including message-only instants. -/
  messages : Array Message := #[]
  /-- Complete records written to STD.TEXTIO.OUTPUT, including empty records. -/
  outputLines : Array String := #[]
  /-- Final contents of the external files supplied or created during this run. -/
  files : Files := []
  /-- Initial instant and each completed update, including wake-ups with no changes.
  A requested stop between updates adds a final observation at the bound. -/
  instants : Array Instant := #[{}]
  /-- Current execution status, including whether the run reached its time limit. -/
  completion : Completion := .active
  deriving Repr, BEq, Inhabited

/-- Whether a report or failed assertion reached error or failure severity,
independently of the configured stopping policy. -/
def Trace.hasErrors (trace : Trace) : Bool :=
  trace.messages.any fun message => compare message.severity Severity.error != .lt

/-- Physical time at the end of the observation window, in femtoseconds. -/
def Trace.timeFs (trace : Trace) : Nat :=
  (trace.instants.back?.getD {}).timeFs

/-- Elapsed time at the end of the observation window. -/
def Trace.elapsed (trace : Trace) : Duration := ⟨trace.timeFs⟩

/-- Delta index at the end of the observation window. -/
def Trace.lastDelta (trace : Trace) : Nat :=
  (trace.instants.back?.getD {}).delta

/-- Look up a full instance path or an unambiguous local declaration name. -/
def Trace.signal? (trace : Trace) (name : String) : Option Signal := do
  let [signal] := trace.signals.toList.filter fun s => s.path == name || s.name == name
    | none
  return signal

/-- Return the initial value and all changes with their exact physical times and deltas.
Supply the full path or a unique local name. -/
def Trace.history (trace : Trace) (path : String) : Option (List (Instant × Value)) := do
  let signal ← trace.signal? path
  let changes := trace.events.toList.filterMap fun event =>
    if event.object != signal.object then none
    else some ({timeFs := event.timeFs, delta := event.delta}, event.value)
  return ({}, signal.initial) :: changes

/-- Delta-indexed samples for a zero-time trace. Use `history` for timed traces. -/
def Trace.samples (trace : Trace) (path : String) : Option (List (Nat × Value)) := do
  guard (trace.timeFs == 0)
  return (← trace.history path).map fun (instant, value) => (instant.delta, value)

/-- Current object values by elaborated object ID. Signals are read from this
immutable snapshot throughout a process execution phase. -/
abbrev Values := Array (Option Value)

/-- A driver update evaluated when a signal assignment executes. -/
structure Transaction where
  /-- Absolute due time in femtoseconds. A zero delay targets the next delta. -/
  timeFs : Nat
  /-- A captured driving value, or a null transaction disconnecting this driver. -/
  value : Option Value
  deriving Repr, BEq, Inhabited

/-- Nonempty projected waveforms by driver index, in increasing due-time order. -/
abbrev Pending := Std.TreeMap Nat (List Transaction)

/-- A computed value with its array bounds in declaration order. Scalar
and record operands have no indices. Carrying these together preserves the
range of a function result even after its local bindings have gone away. -/
structure Operand where
  /-- Scalar, record or array contents. -/
  value : Value
  /-- Actual index ranges, one for each dimension of an array. -/
  indices : List Concurrent.Bounds := []
  /-- The element subtype of an array or the fields of a record. These
  carry nested ranges across a call even after the caller has suspended. -/
  components : List Concurrent.SubtypeInstance := []
  /-- Only declarations own file and protected handles. Formals merely borrow them. -/
  owned : Bool := false
  deriving Inhabited

/-- Attach the complete subtype of an object to its current value. -/
def Operand.ofSubtype (value : Value) (subtype : Concurrent.SubtypeInstance) : Operand :=
  {value, indices := subtype.indices, components := subtype.components}

/-- Lexically scoped values, newest first. Process variables form the persistent
suffix. Each iteration and subprogram call pushes only its own declarations. -/
abbrev Locals := List (DeclId × Operand)

/-- History of one scalar signal or vector element. Activity includes transactions
that leave the effective value unchanged. The initial value counts as neither. -/
structure History where
  /-- Effective value visible to all processes in this cycle. -/
  current : Value
  /-- A register retains this driving value even if an effective force hides it. -/
  registerValue : Option Value := none
  /-- Value immediately before the most recent event, initially the starting value. -/
  previous : Value
  /-- Most recent change of effective value, including its delta index. -/
  lastEvent : Option Instant := none
  /-- Most recent update of a contributing source, including its delta index. -/
  lastActive : Option Instant := none
  deriving Inhabited, Repr, BEq

/-- Scheduled behavior of one signal-valued attribute. Time parameters are
static, nonnegative intervals in femtoseconds. -/
inductive ImplicitKind where
  /-- Fall on an event and rise after a full event-free interval. -/
  | stable (timeFs : Nat)
  /-- Fall on activity and rise after a full transaction-free interval. -/
  | quiet (timeFs : Nat)
  /-- Toggle once per cycle of activity, including same-value transactions. -/
  | transaction
  /-- Copy the effective value through a transport delay. -/
  | delayed (timeFs : Nat)
  deriving BEq, Inhabited

/-- A signal selection bound to history slots in left-to-right order. -/
structure Observation where
  /-- Scalar history slots in declaration order, including delayed subelements. -/
  slots : List Nat
  /-- Subtype for reconstructing a composite. An unshaped observation is scalar. -/
  shape : Option Concurrent.SubtypeInstance := none
  deriving BEq, Inhabited

/-- An implicit signal follows an explicit selection or an earlier implicit
signal. The order of allocation is the order of update. -/
structure ImplicitSignal where
  /-- Signal whose events or activity trigger this attribute. -/
  source : Observation
  /-- Attribute and elaborated interval. -/
  kind : ImplicitKind
  /-- First history slot of the result. A delayed composite reserves one
  slot per scalar leaf, sharing a single transport queue. -/
  firstSlot : Nat
  /-- First use of this signal, for scheduling diagnostics. -/
  origin : Origin
  deriving Inhabited

/-- A delayed copy has the same width as its source. Other signal
attributes have one scalar result regardless of their prefix. -/
def ImplicitSignal.width (signal : ImplicitSignal) : Nat :=
  match signal.kind with
  | .delayed _ => signal.source.slots.length
  | _ => 1

/-- A composite copy preserves the subtype, including null ranges. -/
def ImplicitSignal.output (signal : ImplicitSignal) : Observation :=
  let shape := match signal.kind with
    | .delayed _ => signal.source.shape
    | _ => none
  {slots := List.range' signal.firstSlot signal.width, shape}

/-- Immutable observation shared by every process in an activation phase. -/
structure Snapshot where
  /-- Physical time and delta at which to interpret signal attributes. -/
  now : Instant
  /-- Explicit scalar histories followed by implicit signals in allocation order. -/
  history : Array History
  /-- Individual process driving values. A disconnected driver has no value. -/
  drivers : Array (Option Value)

/-- The same connection and cursor survive the start of simulation. -/
abbrev FileHandle := Semantic.FileHandle

/-- Mutable VHDL objects are local to a run. Changes are visible to the
next statement, including calls and processes within the same delta. -/
structure Storage extends FileStore where
  /-- Last result of each directional conversion. Inactive sources retain
  their contribution without repeating a function's side effects. -/
  conversions : Std.TreeMap Nat Value := {}
  /-- Addresses are never reused, so an invalid alias cannot designate a later allocation. -/
  next : Nat := 0
  /-- Designated variables with their bounds at allocation time. -/
  heap : Std.TreeMap Nat Operand := {}
  /-- Private variables indexed by protected object identity. -/
  members : Std.TreeMap Nat Locals := {}
  /-- Bound checked before allocating field padding or extending a line. -/
  maxLength : Nat
  deriving Inhabited

/-- A scheduled change to one side of a signal. Release is distinct from
an absent request, since even a redundant release causes activity. -/
inductive ForceAction where
  /-- Install the sampled value at the next signal update. -/
  | force (value : Value)
  /-- Remove a prior override at the next signal update. -/
  | release
  deriving Inhabited

/-- Requests affecting one scalar in the upcoming delta cycle. -/
structure ForceChange where
  /-- OUT requests change the value supplied towards the parent. -/
  driving : Option ForceAction := none
  /-- IN requests change what readers and child inputs see. -/
  effective : Option ForceAction := none
  deriving Inhabited

/-- Scalar slot indices, independent of the process driver table. -/
abbrev ForceBatch := Std.TreeMap Nat ForceChange

/-- Overrides in effect after the last signal update. -/
structure Forces where
  /-- Driving overrides before outward port propagation. -/
  driving : Std.TreeMap Nat Value := {}
  /-- Effective overrides after inward port propagation. -/
  effective : Std.TreeMap Nat Value := {}
  deriving Inhabited

/-- Execution state shared by one process activation and its nested calls. -/
structure Activation where
  /-- Function depth is bounded even when the instruction budget is large. -/
  depth : Nat := 0
  /-- Transactions scheduled by this process, shared with nested function calls. -/
  pending : Pending := {}
  /-- Requests accumulated across all activations since the last update. -/
  requests : ForceBatch := {}
  /-- Final registry, including attributes compiled after a recursive call site. -/
  implicitSignals : Array ImplicitSignal
  /-- Call bounds for this activation, including functions in wait conditions. -/
  limits : Limits
  /-- Updated enclosing variables after an impure call inside an expression. -/
  effects : Option Locals := none
  /-- Number of instructions still allowed before suspension. -/
  remaining : Nat
  /-- A port conversion runs during signal update, outside a process. -/
  inConversion : Bool := false
  /-- Index of the process that owns the activation. -/
  process : ProcessId
  /-- Instance-qualified name of that process. -/
  path : String
  /-- The configured cutoff for reports and assertions. -/
  stopSeverity : Option Severity
  /-- Object and file state carried through nested calls and returned on every exit. -/
  storage : Storage
  /-- Messages produced by this activation, including nested function calls. -/
  messages : Array Message := #[]

/-- Immediate completion unwinds nested calls while preserving the message
log. Simulator errors still propagate through the outer `Result`. -/
abbrev Runtime := ExceptT Completion (StateT Activation Result)

/-- Newer local frames sit in front of the caller's variables. Preserve those
bindings when a nested expression updates an enclosing variable. -/
def currentLocals (locals : Locals) : Runtime Locals := do
  let some changed := (← get).effects | return locals
  return locals.take (locals.length - changed.length) ++ changed

/-- Move expression side effects into the continuation before changing frames. -/
def flushLocals (locals : Locals) : Runtime Locals := do
  let result ← currentLocals locals
  modify fun state => {state with effects := none}
  return result

/-- An expression bound to its elaborated instance and lexical scope. -/
abbrev ReadValue := Snapshot → Locals → Runtime Value

/-- Evaluate contents and bounds together, including at a function return. -/
abbrev ReadOperand := Snapshot → Locals → Runtime Operand

/-- A variable target whose indices have already been evaluated. -/
abbrev WriteValue := Value → Locals → Runtime Locals

/-- An output formal and its caller-side destination, retained across waits. -/
structure CopyBack where
  /-- Declaration holding the final value in the callee. -/
  formal : DeclId
  /-- Caller address captured when the procedure was invoked. -/
  write : WriteValue
  /-- Conversion evaluated at return, after any waits in the procedure. -/
  convert : Option ReadValue := none

/-- Evaluate actuals in the caller, then initialize the callee in declaration order. -/
abbrev EnterFrame := Snapshot → Locals → Runtime (Locals × List CopyBack)

/-- Process instructions retain the rest of each loop and call across waits.
An assignment evaluates against a shared signal snapshot and the current frame. -/
inductive Instruction where
  /-- Evaluate the optional integer argument at the call site and end this run. -/
  | terminate (action : EnvironmentProcedure) (status : Option ReadValue) (origin : Origin)
  /-- A report, or an assertion with a condition. Evaluate the optional
  message and severity only if the assertion fails. -/
  | emit (condition message severity : Option ReadValue) (origin : Origin)
  /-- Schedule transactions on the bound driver at the current time. -/
  | assign (schedule : Snapshot → Locals → Runtime Unit)
  /-- Update a variable immediately so the following statement sees the new value. -/
  | store (update : Snapshot → Locals → Runtime Locals)
  /-- Choose a statement sequence at execution time. -/
  | branch (test : ReadValue) (yes no : List Instruction)
  /-- Evaluate the selector once and dispatch to the matching alternative. -/
  | caseOf (selector : ReadValue) (arms : List ((Value → Bool) × List Instruction))
      (origin : Origin)
  /-- Suspend until a qualifying event or an independent timeout. -/
  | suspend (signals : List Nat) (condition : Option ReadValue)
      (delay : Option (Snapshot → Locals → Runtime Nat))
  /-- Evaluate the discrete bounds once on entry to a for loop. -/
  | forLoop (scope : ScopeId) (parameter : DeclId) (bounds : Snapshot → Locals → Runtime Concurrent.Bounds)
      (body : List Instruction)
  /-- Resume a for loop at the next discrete value without expanding its range. -/
  | iteration (scope : ScopeId) (parameter : DeclId) (value : Value) (direction : Direction)
      (remaining : Nat) (body : List Instruction)
  /-- Recheck a while condition or repeat an unconditional loop. -/
  | repeatLoop (scope : ScopeId) (test : Option ReadValue) (body : List Instruction)
  /-- The next iteration and the size of the environment outside this loop. -/
  | endLoop (scope : ScopeId) (outerSize : Nat) (again : List Instruction)
  /-- Unwind to a named loop, optionally starting its next iteration. -/
  | transfer (scope : ScopeId) (again : Bool) (condition : Option ReadValue)
  /-- Prepare a fresh frame, retaining this call site's signal aliases. -/
  | call (prepare : Array ImplicitSignal → Except Diagnostics (EnterFrame × List Instruction))
  /-- Leave just the callee's scope and copy its output values back to the caller. -/
  | endCall (outerSize : Nat) (outputs : List CopyBack)
  /-- A function returns a value. A procedure returns to the nearest call boundary. -/
  | return_ (value : Option ReadOperand)

/-- A compiled process and its suspended continuation. A process restarts its
body after the last statement, as required for an implicit process loop. -/
structure ProcessState where
  /-- Source site for reporting execution limits. -/
  origin : Origin
  /-- Code to restart when execution reaches the end of the process. -/
  body : List Instruction
  /-- Remaining instructions, including loop iterations and caller continuations. -/
  rest : List Instruction := []
  /-- Values retained across suspension. -/
  locals : Locals := []
  /-- Run in the postponed phase after ordinary processes. -/
  postponed : Bool := false
  /-- A postponed process has resumed and awaits the final delta of this time. -/
  ready : Bool := false
  /-- History slots whose events can resume this wait. -/
  sensitivity : List Nat := []
  /-- Predicate checked on a sensitivity event, independently of the timeout. -/
  condition : Option ReadValue := none
  /-- Absolute timeout in femtoseconds, absent for an indefinite wait. -/
  wakeAt : Option Nat := none

/-- STRING elements use the predefined CHARACTER enumeration positions. -/
def messageText (value : Value) (origin : Origin) : Result String := do
  let .array chars := value | errorAt origin .typeMismatch "expected a STRING report"
  let mut text := ""
  for item in chars do
    let .enumeration n := item | errorAt origin .typeMismatch "expected a CHARACTER"
    if n ≥ 256 then errorAt origin .invalidLiteral "invalid CHARACTER in report"
    text := text.push (Char.ofNat n)
  return text

/-- Decode the checked SEVERITY_LEVEL enumeration without using its spelling. -/
def messageSeverity (value : Value) (origin : Origin) : Result Severity := do
  match value with
  | .enumeration 0 => return .note
  | .enumeration 1 => return .warning
  | .enumeration 2 => return .error
  | .enumeration 3 => return .failure
  | _ => errorAt origin .typeMismatch "expected SEVERITY_LEVEL"

/-- A user-defined resolver can emit messages as well as a value.
The scheduler timestamps them during the signal update phase. -/
abbrev Resolver := List Value → Result (Value × Array Message)

/-- A conversion compiled in the caller's scope. Each direction has its
own source bounds, destination slots and entry in the simulation's cache. -/
structure PortTransfer where
  /-- Driving or effective value consumed by this conversion. -/
  source : Concurrent.Selected
  /-- Selected signal that receives the result. -/
  target : Concurrent.Selected
  /-- Evaluate the unary conversion with the sampled value. -/
  apply : Snapshot → Value → Runtime Value
  /-- Location of the conversion for runtime diagnostics. -/
  origin : Origin
  /-- Enclosing instance in which the association was written. -/
  path : String

/-- Sources of a scalar signal or one element of a vector. Direct port mappings
carry driving values out of the instance and effective values into it. -/
structure Route where
  /-- Declaration used in driver and resolution diagnostics. -/
  origin : Origin
  /-- Value used in the absence of sources and to initialize process drivers. -/
  initial : Value
  /-- Resolution function selected by this signal's scalar or element subtype. -/
  resolve : Option Resolver := none
  /-- At the last leaf of a whole-composite resolver, the subtype and
  number of consecutive leaves resolved together in the outward pass. -/
  group : Option (Concurrent.SubtypeInstance × Nat) := none
  /-- An implicit guard gets its current value from the ordered implicit update pass. -/
  isGuard : Bool := false
  /-- A register retains its driving value when its last driver disconnects. -/
  isRegister : Bool := false
  /-- Local driver indices for this element. -/
  drivers : List Nat := []
  /-- Slots of child ports contributing their driving values. -/
  outputs : List Nat := []
  /-- Permutation from direct then converted sources to child instance order
  for a whole-composite resolver. Empty when no reordering is needed. -/
  portOrder : List Nat := []
  /-- Actual supplying the effective value of an input or bidirectional port. -/
  input : Option Nat := none
  /-- Conversion indices evaluated at the end of the actual's resolution group. -/
  outward : List Nat := []
  /-- Input conversion evaluated on the first leaf of an input or inout port. -/
  inward : Option Nat := none
  deriving Inhabited

/-- A same-cycle update in dependency order. A block guard reads its
condition only on initialization or activity of one of its dependencies.
Input ports carry the new guard value down the hierarchy in the same pass. -/
inductive ImplicitUpdate where
  /-- Index in the attribute registry, also used to look up pending timers. -/
  | attribute_ (index : Nat)
  /-- Slot, dependencies, condition and hierarchical diagnostic path. -/
  | guard_ (slot : Nat) (sources : List Nat) (read : ReadValue) (path : String)
  /-- A direct input port receiving a guard or a port connected to one. -/
  | input (slot parent : Nat)

/-- Static connections shared by successive simulation states. -/
structure Kernel where
  /-- Checked hierarchy supplying object identities, subtypes and source locations. -/
  design : Concurrent.Design
  /-- First scalar slot of each object. Vector slots follow left-to-right order. -/
  offsets : Array Nat
  /-- Complete ordinal path to absolute slot for nested components. -/
  slots : Std.HashMap (Nat × List Nat) Nat
  /-- Scalar signal routes in parent-before-child order. -/
  routes : Array Route
  /-- Each forward and reverse conversion has a distinct index. -/
  transfers : Array PortTransfer := #[]
  /-- Shared implicit signals allocated while compiling processes. -/
  implicitSignals : Array ImplicitSignal := #[]
  /-- Same-cycle propagation order for guards, their ports and signal attributes. -/
  implicitUpdates : Array ImplicitUpdate := #[]
  /-- Per-activation instruction and call limits. -/
  limits : Limits
  /-- Threshold passed to every activation, including postponed processes. -/
  stopSeverity : Option Severity := some .failure

/-- Look up a checked leaf. A record field and every index dimension
contribute to its identity, even when two inner positions coincide. -/
def Kernel.slot (kernel : Kernel) (leaf : Concurrent.SignalLeaf) : Nat :=
  kernel.slots.get! (leaf.object.index, leaf.path)

/-- Simulation state at the end of initialization or one complete simulation cycle. -/
structure State where
  /-- Immutable signal routing and design metadata. -/
  kernel : Kernel
  /-- Suspended processes in elaboration order. -/
  processes : Array ProcessState
  /-- Effective values available for the next process activation. -/
  values : Values
  /-- Per-element history after the last complete update phase. -/
  history : Array History
  /-- Current driving value by driver index, absent while disconnected. -/
  drivers : Array (Option Value)
  /-- Future driver waveforms, including transactions due in the next delta. -/
  pending : Pending
  /-- Active driving and effective overrides, indexed by scalar signal slot. -/
  forces : Forces := {}
  /-- Changes due next delta, even when there are no driver transactions. -/
  requests : ForceBatch := {}
  /-- Future attribute updates indexed by implicit signal number. -/
  timers : Pending := {}
  /-- Persistent heap, protected objects and files shared across activations. -/
  storage : Storage
  /-- All observations so far. -/
  trace : Trace

end LeanVHDL.Simulation
