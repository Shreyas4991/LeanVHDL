/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Evaluate
import LeanVHDL.Widgets.Export
import LeanVHDL.Widgets.Navigation
import LeanVHDL.Widgets.Viewer
import ProofWidgets.Component.Basic

/-!
# Signal waveforms in the Lean Infoview

`#trace_vhdl` simulates an embedded design and displays the effective values of
its signals. A shared, sparse representation supplies both the interactive
ProofWidgets timeline and the text table printed by Lean in a terminal.
Both cursors, the viewport and the visible signals can change without running
the simulation again. The widget retains all deltas even when it first shows
only settled values.
-/

namespace LeanVHDL.Widgets

open Simulation ResolvedCore.Semantic

/-- A labelled position on the timeline. -/
structure Tick where
  /-- Decimal femtoseconds as a string to preserve integers beyond JavaScript's safe range. -/
  timeFs : String
  /-- Delta index within this physical time, retained when the display unit changes. -/
  delta : Nat
  /-- Human-readable physical time or expanded delta label in the initial unit. -/
  label : String
  deriving Lean.ToJson, Lean.FromJson, Inhabited

/-- A new value starting at a particular tick, held until the next sample. -/
structure Sample where
  /-- Index in the waveform's displayed tick array. -/
  tick : Nat
  /-- Value as a VHDL literal or a number. -/
  value : String
  deriving Lean.ToJson, Lean.FromJson

/-- One signal on the timeline. -/
structure Row where
  /-- Full instance path, including the signal name. -/
  path : String
  /-- Local signal name as written in the declaration. -/
  name : String
  /-- Instance names from the top entity down to the owning instance. -/
  hierarchy : Array String
  /-- Exact identifier to reveal when the source document is known. -/
  location : Option Lean.Lsp.Location
  /-- Declared indices for expanding bit and logic vectors in the viewer. -/
  vectorRange : Option VectorRange := none
  /-- Draw a two-level waveform for the literals 0 and 1. -/
  binary : Bool
  /-- Initial sample followed by effective changes in delta order. -/
  samples : Array Sample
  deriving Lean.ToJson, Lean.FromJson

/-- A message attached to the waveform, independent of the selected signal
or whether the viewer currently collapses delta cycles. -/
structure Notice where
  /-- Exact femtoseconds as a decimal string for the JavaScript viewer. -/
  timeFs : String
  /-- Physical time in the original display unit for the terminal. -/
  time : String
  /-- Simulation delta at which the statement executed. -/
  delta : Nat
  /-- VHDL report or failed assertion. -/
  kind : String
  /-- VHDL severity level. -/
  severity : String
  /-- Full instance and process path. -/
  path : String
  /-- Raw report text. -/
  text : String
  /-- Human-readable source position, falling back to the design index and byte offset. -/
  site : String
  /-- Editor target for the statement when source metadata is available. -/
  location : Option Lean.Lsp.Location
  deriving Lean.ToJson, Lean.FromJson

/-- Resolve a statement site in its own design unit, including package bodies. -/
private def statementSite (origin : ResolvedCore.Origin)
    (documents : Array (Option SourceDocument)) : String × Option Lean.Lsp.Location :=
  let location := do
    let doc ← documents[origin.source]?.join
    doc.spanLocation? (← origin.span)
  let site := match location with
    | some loc =>
      let file := (System.Uri.fileUriToPath? loc.uri).bind (·.fileName)
      s!"{file.getD loc.uri}:{loc.range.start.line + 1}:{loc.range.start.character + 1}"
    | none =>
      let offset := origin.span.map (fun span => s!", byte {span.start}")
      s!"source {origin.source}{offset.getD ""}"
  (site, location)

/-- Details for the final STD.ENV call. The time is kept separate from the
message list because termination is independent of the severity policy. -/
structure ExitSite where
  /-- Execution time in the original terminal display unit. -/
  time : String
  /-- Delta at which the procedure executed. -/
  delta : Nat
  /-- Full process path. -/
  path : String
  /-- Source position for text and link labels. -/
  site : String
  /-- Editor target of the procedure call when source metadata is available. -/
  location : Option Lean.Lsp.Location
  deriving Lean.ToJson, Lean.FromJson

/-- Format a message using the document of its statement, which may belong
to a package imported by the design that owns the process. -/
private def notice (m : Simulation.Message) (unit : TimeUnit)
    (documents : Array (Option SourceDocument)) : Notice :=
  let (site, location) := statementSite m.origin documents
  { timeFs := toString m.instant.timeFs, time := m.instant.time.format unit
    delta := m.instant.delta, kind := toString m.kind, severity := toString m.severity
    path := m.path, text := m.text, site, location }

/-- Display data shared by the Infoview and terminal renderers. -/
structure Waveform where
  /-- Ordered physical times or individual delta cycles. -/
  ticks : Array Tick
  /-- True when individual delta cycles occupy equal-width columns. -/
  expanded : Bool
  /-- VHDL symbols and their exact femtosecond scales, encoded as decimal strings. -/
  units : List (String × String) :=
    TimeUnit.all.map fun u => (u.symbol, toString u.scaleFs)
  /-- Largest common unit that keeps every tick integral. -/
  autoUnit : String
  /-- Initial display choice, or "auto" for the common unit. -/
  unit : String
  /-- Axis description shared by the widget and terminal. -/
  axis : String
  /-- Reason for completion, including the optional STD.ENV status. -/
  status : String
  /-- Call site when STOP or FINISH ended the run. -/
  exitSite : Option ExitSite := none
  /-- Selected signals in elaboration order. -/
  rows : Array Row
  /-- All simulation messages, including those from processes without any signal rows. -/
  messages : Array Notice := #[]
  /-- Completed TEXTIO records in execution order, independent of severity filters. -/
  outputLines : Array String := #[]
  deriving Lean.ToJson, Lean.FromJson

/-- Render scalar literals and vector elements in the declared left-to-right order. -/
private def label (signal : Signal) : ResolvedCore.Semantic.Value → String
  | .enumeration i => signal.literals[i]?.getD "?"
  | .number n => toString n
  | .array elements => String.join (elements.map fun
    | .enumeration i => signal.literals[i]?.getD "?"
    | _ => "?")
  | _ => "?"

/-- Use one scale for the entire timeline. Zero does not affect the greatest
common divisor, so an initial zero inherits the scale of the later ticks. -/
private def commonUnit (trace : Trace) : TimeUnit :=
  TimeUnit.largestExact (trace.instants.foldl (fun g t => Nat.gcd g t.timeFs) 0)

/-- Collect sparse changes in a single pass. A local name must be unique
across the hierarchy. A full instance path disambiguates repeated names.
The interactive view retains hidden deltas for on-demand expansion. -/
def Waveform.ofTrace (result : Trace) (name : Option String := none)
    (deltas : Option Bool := none) (unit : Option TimeUnit := none)
    (interactive : Bool := false) (doc : Option SourceDocument := none)
    (imports : Array (Option SourceDocument) := #[]) :
    Except String Waveform := do
  let (result, name) ← match name.bind result.signal? with
    | some signal => do
      let filtered := {result with
        signals := #[signal],
        events := result.events.filter (·.object == signal.object)}
      pure (← filtered.waveforms, none)
    | none => do pure (← result.waveforms, name)
  let expanded := deltas.getD (result.timeFs == 0)
  let automatic := commonUnit result
  let display := unit.getD automatic
  let axis := if !expanded then "Time" else if result.timeFs == 0 then s!"0 {display}"
    else "Time · Δ"
  let call (name : String) (request : ExitRequest) :=
    "std.env." ++ name ++ (request.status.map (fun n => s!"({n})")).getD ""
  let status := match result.completion with
    | .active => "Active"
    | .quiescent => "Quiescent"
    | .timeLimit => "Time limit"
    | .severityLimit => "Stopped on severity"
    | .stopped request => call "stop" request
    | .finished request => call "finish" request
  let mut ticks : Array Tick := #[]
  let mut positions : Std.HashMap (Nat × Nat) Nat := {}
  for instant in result.instants do
    if interactive || expanded || instant.delta == 0 then
      let time := instant.time.format display
      let label := if !expanded then time else if result.timeFs == 0 then s!"Δ{instant.delta}"
        else s!"{time} Δ{instant.delta}"
      ticks := ticks.push {timeFs := toString instant.timeFs, delta := instant.delta, label}
    positions := positions.insert (instant.timeFs, instant.delta) (ticks.size - 1)
  let signals ← match name with
    | none => pure result.signals
    | some path => do
      let some signal := result.signal? path
        | throw s!"unknown or ambiguous signal '{path}', use a full instance path"
      pure #[signal]
  let documents := imports.push doc
  let exitSite := result.completion.exitRequest?.map fun request =>
    let (site, location) := statementSite request.origin documents
    { time := request.instant.time.format display, delta := request.instant.delta
      path := request.path, site, location : ExitSite }
  let mut indices : Std.TreeMap Nat Nat := {}
  let mut rows : Array Row := #[]
  for signal in signals do
    indices := indices.insert signal.object.index rows.size
    rows := rows.push {
      path := signal.path
      name := signal.name
      hierarchy := signal.hierarchy
      vectorRange := signal.vectorRange
      location := documents[signal.origin.source]?.join.bind
        (·.location? signal signal.origin.source)
      binary := signal.literals == #["0", "1"] && signal.vectorRange.isNone
      samples := #[{tick := 0, value := label signal signal.initial}] }
  for event in result.events do
    if let some i := indices.get? event.object.index then
      let some tick := positions.get? (event.timeFs, event.delta)
        | throw "signal event has no corresponding simulation instant"
      let sample : Sample := {tick, value := label signals[i]! event.value}
      rows := rows.modify i fun row =>
        let prior := if row.samples.back?.any (·.tick == tick) then row.samples.pop else row.samples
        {row with samples := prior.push sample}
  -- Only two-level IEEE traces can use a binary path. Keep X, Z and weak levels visible.
  for signal in signals, i in [:signals.size] do
    if signal.type.template == Builtin.logic then
      rows := rows.modify i fun row =>
        {row with binary := row.samples.all (fun s => s.value == "0" || s.value == "1")}
  return {
    ticks, expanded, axis, status, exitSite, rows
    outputLines := result.outputLines
    messages := result.messages.map (notice · display documents)
    autoUnit := automatic.symbol
    unit := (unit.map TimeUnit.symbol).getD "auto" }

/-- Show the first and last cycles of long runs without expanding the whole trace. -/
private def Waveform.table (wave : Waveform) : String := Id.run do
  if wave.rows.isEmpty then return s!"{wave.ticks.back!.label}  (no signals)"
  let mut indices := #[]
  for i in [:wave.ticks.size] do
    if wave.expanded || wave.ticks[i + 1]?.all (·.delta == 0) then
      indices := indices.push i
  let count := indices.size
  let shown := if count ≤ 12 then indices.toList
    else ((indices.extract 0 6) ++ (indices.extract (count - 6) count)).toList
  let lines := (wave.axis :: shown.map (fun i => wave.ticks[i]!.label)) ::
    wave.rows.toList.map fun row =>
    row.path :: shown.map fun d =>
      (row.samples.findRev? (·.tick ≤ d)).map (·.value) |>.getD "?"
  let widths := lines.foldl (fun widths line =>
    List.zipWith max widths (line.map String.length)) (List.replicate (shown.length + 1) 0)
  return String.intercalate "\n" <| lines.map fun line => Id.run do
    let mut cells := #[]
    for cell in line, width in widths, i in [:line.length] do
      if count > 12 && i == 7 then cells := cells.push "…"
      let pad := String.ofList (List.replicate (width - cell.length) ' ')
      cells := cells.push (if i == 0 then cell ++ pad else pad ++ cell)
    return String.intercalate "  " cells.toList

/-- Print each message with its exact delta even when the signal table
shows only settled values. A severity stop leaves the partial table visible. -/
def Waveform.toText (wave : Waveform) : String := Id.run do
  let table := String.intercalate "\n" (wave.table :: wave.outputLines.toList)
  if wave.messages.isEmpty && wave.exitSite.isNone then return table
  let lines := wave.messages.toList.map fun m =>
    s!"{m.time} Δ{m.delta}  [{m.severity}] {m.path}  {m.kind}: {m.text}  ({m.site})"
  let ending := match wave.exitSite with
    | none => wave.status
    | some e => s!"{e.time} Δ{e.delta}  {e.path}  {wave.status}  ({e.site})"
  return String.intercalate "\n" (table :: lines ++ [ending])

/-- The widget receives just the requested rows and a reference to the full run.
File serialization happens only after a click in the export toolbar. -/
structure WaveformProps where
  /-- Display state and samples for the selected signals. -/
  wave : Waveform
  /-- Server-side trace, independent of filters or display preferences. -/
  source : Lean.Server.WithRpcRef Trace
  deriving Lean.Server.RpcEncodable

/-- Interactive signal plots with a shared viewport, two cursors and a hierarchy browser. -/
@[widget_module]
def waveform : ProofWidgets.Component WaveformProps where
  javascript := viewerScript

/-- Log one interactive message with a plain-text alternative for headless Lean. -/
def showTrace (result : Except String Trace) (name : Option String)
    (deltas : Option Bool) (unit : Option TimeUnit := none)
    (doc : Option SourceDocument := none)
    (imports : Array (Option SourceDocument) := #[]) : Lean.CoreM Unit := do
  let trace ← match result with
    | .ok trace => pure trace
    | .error message => throwError "{message}"
  let wave ← match Waveform.ofTrace trace name deltas unit true doc imports with
    | .ok wave => pure wave
    | .error message => throwError "{message}"
  let props : WaveformProps := {wave, source := ← Lean.Server.WithRpcRef.mk trace}
  let widget ← Lean.Widget.WidgetInstance.ofHash waveform.javascriptHash
    (Lean.Server.rpcEncode props)
  Lean.logInfo (.ofWidget widget (Lean.toMessageData wave.toText))

/-- Evaluate the design once and attach editor locations independently of the trace. -/
def showDesign (source : VHDLFrontEnd.CST.Tree) (ref : Option SourceReference)
    (top name : Option String) (stop : Option Nat) (deltas : Option Bool)
    (unit : Option TimeUnit)
    (imports : List (VHDLFrontEnd.CST.Tree × Option SourceReference) := [])
    (stopSeverity : Option Severity := some .failure) (inputLines : List String := [])
    (genericMap : Option String := none) (files : Simulation.Files := []) :
    Lean.CoreM Unit := do
  let doc ← SourceDocument.resolve source ref
  let docs ← imports.mapM fun (tree, loc) => SourceDocument.resolve tree loc
  let result := LeanVHDL.trace source top {untilFs := stop, stopSeverity, inputLines, files}
    (imports.map Prod.fst) genericMap
  showTrace result name deltas unit doc docs.toArray

end LeanVHDL.Widgets

namespace LeanVHDL

/-- Named settings for the simulation and its display. Settings may appear in any order. -/
declare_syntax_cat vhdlTraceOption

syntax "(" &"imports" " := " "[" term,* "]" ")" : vhdlTraceOption
syntax "(" &"top" " := " str ")" : vhdlTraceOption
syntax "(" &"genericMap" " := " str ")" : vhdlTraceOption
syntax "(" &"until" " := " num ppSpace ident ")" : vhdlTraceOption
syntax "(" &"until" " := " scientific ppSpace ident ")" : vhdlTraceOption
syntax "(" &"unit" " := " ident ")" : vhdlTraceOption
syntax "(" &"inputLines" " := " term ")" : vhdlTraceOption
syntax "(" &"files" " := " term ")" : vhdlTraceOption
syntax "(" &"stopSeverity" " := " term ")" : vhdlTraceOption
syntax "(" &"deltas" " := " term ")" : vhdlTraceOption

/-- Validate a physical unit at the command site before elaborating the design. -/
private def traceUnit (id : Lean.Ident) : Lean.MacroM TimeUnit := do
  let some unit := TimeUnit.parse? id.getId.toString
    | Lean.Macro.throwErrorAt id "expected fs, ps, ns, us, ms, sec, min or hr"
  return unit

/-- Convert the numeric literal exactly. Reject a stop between simulation ticks. -/
private def traceStop (literal : Lean.Syntax) (id : Lean.Ident) : Lean.MacroM Duration := do
  let unit ← traceUnit id
  if let some n := literal.isNatLit? then return Duration.of n unit
  let some (mantissa, divide, exponent) := literal.isScientificLit?
    | Lean.Macro.throwErrorAt literal "expected a numeric duration"
  let factor : Rat := 10 ^ exponent
  let amount : Rat := if divide then mantissa / factor else mantissa * factor
  let some stop := Duration.ofRat? amount unit
    | Lean.Macro.throwErrorAt literal "stop time must be a whole number of femtoseconds"
  return stop

/--
`#trace_vhdl design (until := 100 ns)` displays a timed simulation in the
Infoview. The inclusive stop time accepts a whole or fractional duration in
fs, ps, ns, us, ms, sec, min or hr. Omit it to run until quiescence.

The display uses one unit across the timeline. Set it with `(unit := ps)` or
change it in the Infoview without rerunning the simulation. Auto selects the
largest unit that keeps all times integral. Timed runs show settled values
by default. Use `(deltas := true)` to inspect every update at a given time.
Zero-time designs display delta cycles by default.

Use **Save VCD** for settled values or **Save JSON** for the full delta trace.
Both export all signals to a new file beside the Lean document. Viewing a
waveform alone never writes a file.

Use `(inputLines := ["12", "34"])` to supply two records to STD.TEXTIO.INPUT.
Use `(files := Simulation.Files.ofText [("data.txt", ["12", "34"])])` for named input.
Each WRITELINE on OUTPUT adds one record to the display and JSON export.

Reports and failed assertions appear below the signals. Simulation stops at
`failure` by default. Use `(stopSeverity := some .error)` to stop on errors
or `(stopSeverity := none)` to keep recording through every severity.
`std.env.stop` and `std.env.finish` end the run independently of this setting.
The footer shows the call and its optional status.

Drag across a signal or the time ruler to measure an interval. A and B
snap to simulated instants. The shaded region shows the selection and Δt
gives its duration. You can also click to place A, then Shift-click to set
B. Select either cursor to adjust it with the arrows. Use × to clear B.

Use Expand Δ at a cursor to inspect the updates at that time. The Signals
browser filters by instance or path. Arrange reorders or hides rows.
Click a linked signal name to reveal the declaration in the editor.

For a design split across Lean modules, import the modules and list their
quoted designs in dependency order, as in `#trace_vhdl bench (imports := [device])`.
Use `(genericMap := "t => bit, width => 8")` to bind the top entity's
generics. The associations use the VHDL context of that entity.
Select one signal by local name or instance path, as in
`#trace_vhdl design "clk" (top := "bench") (until := 12.5 ns) (unit := ps)`.
In the terminal the same command prints a table. Use `LeanVHDL.trace` to
access the complete trace from a Lean program.
-/
syntax (name := traceVhdl) "#trace_vhdl " term:max (ppSpace str)?
  (ppSpace vhdlTraceOption)* : command

macro_rules
  | `(#trace_vhdl $source:term $[$signal:str]? $[$args:vhdlTraceOption]*) => do
    let mut imports ← `([])
    let mut selected ← `(none)
    let mut genericMap ← `(none)
    let mut stop ← `(none)
    let mut inputLines ← `([])
    let mut files ← `([])
    let mut severity ← `(some LeanVHDL.Simulation.Severity.failure)
    let mut expand ← `(none)
    let mut display ← `(none)
    let mut seen := []
    for arg in args do
      let key := arg.raw[1].getAtomVal
      if seen.contains key then Lean.Macro.throwErrorAt arg s!"duplicate option '{key}'"
      seen := key :: seen
      match arg with
      | `(vhdlTraceOption| (imports := [$sources:term,*])) =>
        let entries ← sources.getElems.mapM fun tree => `(($tree, vhdlLocation% $tree))
        imports ← `([$entries,*])
      | `(vhdlTraceOption| (top := $top:str)) => selected ← `(some $top)
      | `(vhdlTraceOption| (genericMap := $map:str)) => genericMap ← `(some $map)
      | `(vhdlTraceOption| (inputLines := $lines:term)) => inputLines := lines
      | `(vhdlTraceOption| (files := $data:term)) => files := data
      | `(vhdlTraceOption| (stopSeverity := $level:term)) => severity := level
      | `(vhdlTraceOption| (deltas := $flag:term)) => expand ← `(some $flag)
      | `(vhdlTraceOption| (unit := $id:ident)) =>
        let unit ← traceUnit id
        let constructor := Lean.mkIdent (.str ``TimeUnit unit.symbol)
        display ← `(some $constructor)
      | `(vhdlTraceOption| (until := $n:num $id:ident))
      | `(vhdlTraceOption| (until := $n:scientific $id:ident)) =>
        let duration ← traceStop n.raw id
        let fs := Lean.Syntax.mkNumLit (toString duration.timeFs)
        stop ← `(some $fs)
      | _ => Lean.Macro.throwUnsupported
    let name ← match signal with
      | some path => `(some $path)
      | none => `(none)
    `(#eval LeanVHDL.Widgets.showDesign $source (vhdlLocation% $source)
        $selected $name $stop $expand $display $imports $severity $inputLines $genericMap $files)

end LeanVHDL
