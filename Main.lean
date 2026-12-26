/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.CircuitIR.Netlist.Verilog
import LeanVHDL.Simulation
import LeanVHDL.Widgets.Waveform

/-!
# LeanVHDL command line

`eval` evaluates a combinational design for one input vector. `synth` exports
structural Verilog. `simulate` runs a timed testbench, prints the waveform
and optionally saves VCD and JSON. Files are analyzed in the order supplied.

Only this executable translates testbench outcomes into process exit codes.
A failed check still produces a trace. A rejected design never produces one.
-/

open LeanVHDL LeanVHDL.ResolvedCore

/-- Command syntax and supported output destinations. -/
private def usage : String := "usage:
  leanvhdl eval TOP BITS [--work LIB] FILE [FILE ...]
  leanvhdl synth TOP [--hierarchical] [--flatten PATH] [--dont-touch PATH] [--optimize] [--one-hot] [--generic-map LIST] [-o PATH] FILE [FILE ...]
  leanvhdl simulate TOP [OPTIONS] FILE [FILE ...]

Source options for all commands:
  --work LIB             Assign following files to LIB (repeatable, default work)
  --work=LIB             Equivalent spelling
  --                     Treat all remaining arguments as filenames
  TOP is an entity or LIB.ENTITY. An unqualified top uses the last file's library.

Evaluation:
  Binary inputs use 0 and 1. Resolved circuits accept IEEE levels.
  Each INOUT takes an external drive (. for absent) and returns its resolved value.

Synthesis options:
  --hierarchical         Preserve entity boundaries and share matching modules
  --flatten PATH         Inline one instance in a hierarchy (repeatable)
  --dont-touch PATH      Preserve one subtree (repeatable), or '*' for all
  --optimize             Simplify logic. Binary circuits also share and prune gates
  -o, --output PATH      Create a new Verilog file (default - for standard output)
  --generic-map LIST     VHDL associations for the top entity

Simulation options:
  --until TIME           Include all updates through TIME, e.g. 12.5ns
  --strict-bounds        Reject statically provable runtime bounds failures during analysis
  --generic-map LIST     VHDL associations for the top entity, e.g. t => bit, n => 4
  --max-steps N          Total scheduler updates, including delta cycles (default 10000)
  --max-deltas N         Delta cycles at one physical time (default 1000)
  --max-statements N     Process instruction budget per activation (default 10000)
  --stop-severity LEVEL  note, warning, error, failure (default), or none
  --input PATH           Supply records for STD.TEXTIO.INPUT
  --read-file NAME=PATH  Supply a named TEXT file (repeatable)
  --write-file NAME=PATH Save a named TEXT file at a new path (repeatable)
  --vcd PATH             Save settled values to a new VCD file
  --json PATH            Save the full run to a new JSON file

Use - for one output path to stream that format instead of the terminal table."

/-- Each file retains its working library even if a later option changes it. -/
private structure Input where
  /-- Source path, preserved for diagnostics. -/
  path : System.FilePath
  /-- Logical library in which to analyze this file. -/
  library : String

/-- All three commands share source ordering, selected top and option syntax. -/
private structure Arguments where
  /-- Top entity or configuration, including its logical library. -/
  top : Semantic.Concurrent.Top
  /-- Files in analysis order. -/
  inputs : Array Input
  /-- Command-specific flags. Switches have an empty argument. -/
  flags : Array (String × String)

/-- Read each source in its own library without reordering dependency groups. -/
private def Arguments.read (args : Arguments) : IO (List SourceFile) :=
  args.inputs.toList.mapM fun input => SourceFile.read input.path input.library

/-- Use the VHDL lexer so a dot inside an extended identifier stays in the name. -/
private def nameParts (text : String) : Except String (Option String × String) := do
  let invalid := s!"invalid VHDL name '{text}'"
  let .ok tokens := VHDLFrontEnd.lex text | throw invalid
  let ident := fun (t : VHDLFrontEnd.CST.Token) =>
    t.kind == .identifier || t.kind == .extendedIdentifier
  match tokens.toList with
  | [name, _] =>
    unless ident name && text == name.text do throw invalid
    return (none, name.text)
  | [lib, dot, name, _] =>
    unless ident lib && dot.text == "." && ident name && text == lib.text ++ "." ++ name.text do
      throw invalid
    return (some lib.text, name.text)
  | _ => throw invalid

/-- A work option names a single library, never a selected name. -/
private def workLibrary (text : String) : Except String String := do
  let (none, name) ← nameParts text | throw "expected a single library identifier"
  return name

/-- Parse source groups and command options before opening any files.
An explicit library on the top takes precedence over the last source group. -/
private def arguments (top : String) (args : List String) (values switches : List String)
    (repeatable : List String := []) : Except String Arguments := do
  if top.isEmpty || top.startsWith "-" then throw "expected a top entity"
  let (selected, entity) ← nameParts top
  let mut inputs := #[]
  let mut flags : Array (String × String) := #[]
  let mut library := "work"
  let mut needsFile := false
  let mut positional := false
  let mut pending : Option String := none
  for arg in args do
    if let some flag := pending then
      if arg.isEmpty || arg.startsWith "--" || arg == "-o" then throw s!"missing value for {flag}"
      if flag == "--work" then library ← workLibrary arg
      else flags := flags.push (flag, arg)
      pending := none
    else if positional || !arg.startsWith "-" then
      inputs := inputs.push {path := arg, library : Input}
      needsFile := false
    else if arg == "--" then positional := true
    else if arg == "--work" || arg.startsWith "--work=" then
      if needsFile then throw "expected a VHDL file after --work"
      needsFile := true
      if arg == "--work" then pending := some arg
      else library ← workLibrary (arg.drop 7).toString
    else
      let flag := if arg == "-o" then "--output" else arg
      unless values.contains flag || switches.contains flag do throw s!"unknown option '{arg}'"
      if !repeatable.contains flag && flags.any (·.1 == flag) then throw s!"duplicate option {arg}"
      if switches.contains flag then flags := flags.push (flag, "")
      else pending := some flag
  if let some flag := pending then throw s!"missing value for {flag}"
  if needsFile then throw "expected a VHDL file after --work"
  if inputs.isEmpty then throw "expected at least one VHDL file"
  return {top := {entity, library := selected.getD library}, inputs, flags}

/-- Scheduler policy and text or waveform destinations for simulation. -/
private structure Options where
  /-- Native scheduler limits and diagnostic policy. -/
  limits : Simulation.Limits := {}
  /-- Match a compiler run that promotes known bounds warnings to errors. -/
  strictBounds : Bool := false
  /-- VHDL associations in the top entity’s context. -/
  genericMap : Option String := none
  /-- Optional record source for STD.TEXTIO.INPUT. -/
  textInput : Option System.FilePath := none
  /-- Caller-selected host paths for named TEXT input files. -/
  readFiles : List (String × String) := []
  /-- Caller-selected paths for exporting named TEXT files after simulation. -/
  writeFiles : List (String × String) := []
  /-- Optional settled waveform destination. A dash selects standard output. -/
  vcd : Option String := none
  /-- Optional full trace destination. A dash selects standard output. -/
  json : Option String := none

/-- `none` continues after reports and failed assertions, preserving every message. -/
private def parseSeverity (level : String) : Except String (Option Simulation.Severity) :=
  match level.toLower with
  | "note" => .ok (some .note)
  | "warning" => .ok (some .warning)
  | "error" => .ok (some .error)
  | "failure" => .ok (some .failure)
  | "none" => .ok none
  | _ => .error s!"unknown severity '{level}'"

/-- Bind a simulation name to a path chosen explicitly by the CLI user. -/
private def addMapping (files : List (String × String)) (arg : String) :
    Except String (List (String × String)) := do
  let name :: parts := arg.splitOn "=" | throw "expected NAME=PATH"
  let path := String.intercalate "=" parts
  if name.isEmpty || path.isEmpty || path == "-" then throw "expected NAME=PATH"
  if (files.lookup name).isSome then throw s!"duplicate external file '{name}'"
  return files ++ [(name, path)]

/-- All three scheduler budgets are positive counts, independent of physical time. -/
private def budget (flag value : String) : Except String Nat := do
  let some (n + 1) := value.toNat? | throw s!"expected a positive integer for {flag}"
  return n + 1

/-- Validate destinations and scheduler policy before running the design. -/
private def parseOptions (top : String) (args : List String) : Except String (Arguments × Options) := do
  let parsed ← arguments top args
    ["--generic-map", "--until", "--max-steps", "--max-deltas", "--max-statements",
     "--stop-severity", "--input", "--read-file", "--write-file", "--vcd", "--json"]
    ["--strict-bounds"] ["--read-file", "--write-file"]
  let mut options : Options := {}
  for (flag, arg) in parsed.flags do
    match flag with
    | "--until" =>
      let some t := Duration.parse? arg
        | throw s!"invalid duration '{arg}', expected whole femtoseconds, e.g. 12.5ns"
      options := {options with limits.untilFs := some t.timeFs}
    | "--strict-bounds" => options := {options with strictBounds := true}
    | "--generic-map" => options := {options with genericMap := some arg}
    | "--max-steps" => options := {options with limits.maxSteps := ← budget flag arg}
    | "--max-deltas" => options := {options with limits.maxDeltas := ← budget flag arg}
    | "--max-statements" => options := {options with limits.maxStatements := ← budget flag arg}
    | "--stop-severity" => options := {options with limits.stopSeverity := ← parseSeverity arg}
    | "--read-file" => options := {options with readFiles := ← addMapping options.readFiles arg}
    | "--write-file" => options := {options with writeFiles := ← addMapping options.writeFiles arg}
    | "--input" => options := {options with textInput := some arg}
    | "--json" => options := {options with json := some arg}
    | "--vcd" => options := {options with vcd := some arg}
    | _ => throw s!"unknown simulation option '{flag}'"
  if options.vcd.isSome && options.vcd == options.json then
    throw "VCD and JSON must have different destinations"
  return (parsed, options)

/-- Preserve portable nonzero statuses. A failed check cannot be cleared by
a later `finish(0)`. Out-of-range statuses must never wrap around to success. -/
private def exitCode (trace : Simulation.Trace) : UInt32 := Id.run do
  if let some status := trace.completion.exitRequest?.bind (·.status) then
    if status != 0 then
      return if 0 < status && status ≤ 255 then status.toNat.toUInt32 else 1
  if trace.hasErrors || trace.completion == .severityLimit then return 1
  return 0

/-- Run the same stages as `Simulation.runFiles`, attaching the failing
stage and original file locations to diagnostics at the CLI boundary. -/
private def simulate (files : List SourceFile) (top : Semantic.Concurrent.Top) (limits : Simulation.Limits)
    (strictBounds : Bool) (genericMap : Option String) :
    Except String Simulation.Trace := do
  let describe := fun (stage : String) (errors : Diagnostics) =>
    let reason := if errors.any (·.code == .unsupported) then " (unsupported)" else ""
    s!"{stage}{reason}: {SourceFile.formatDiagnostics files top.entity errors}"
  let mapping := genericMap.map fun actuals => {entity := top.entity, library := top.library, actuals : Units.RootMap}
  let program ← (Semantic.Concurrent.analyzeFilesWithBounds files strictBounds mapping).mapError
    (describe "analysis")
  let prepared ← (Simulation.prepare program top limits).mapError (describe "elaboration")
  (Simulation.runPrepared prepared limits).mapError (describe "simulation")

/-- Use the same text view as `#trace_vhdl`. The last file supplies the
main source document and the rest supply earlier source indices. -/
private def printTable (files : List SourceFile) (trace : Simulation.Trace) : IO Unit := do
  let docs ← files.toArray.mapM fun file => do
    let path ← IO.FS.realPath file.name
    return some (Widgets.SourceDocument.ofTree file.tree (System.Uri.pathToUri path) ⟨0, 0⟩)
  let wave ← IO.ofExcept (Widgets.Waveform.ofTrace trace (doc := docs.back?.join)
    (imports := docs.pop))
  IO.println wave.toText
  if wave.messages.isEmpty && wave.exitSite.isNone then IO.println wave.status

/-- Exclusive creation prevents a mistyped output path from truncating a source. -/
private def writeOutput (path text : String) : IO Unit := do
  if path == "-" then
    IO.print text
  else
    IO.FS.withFile path .writeNew fun handle => do
      handle.putStr text
      handle.flush

/-- The synthesis command writes one Verilog file after validating the whole design. -/
private structure SynthOptions where
  /-- Instances whose internal structure must survive optimization. -/
  dontTouch : Array String := #[]
  /-- Instance paths whose logic belongs in the enclosing module. -/
  flatten : Array String := #[]
  /-- Retain entity boundaries and reuse matching specializations. -/
  hierarchical : Bool := false
  /-- Encode enumerated state with one wire per declared literal. -/
  oneHot : Bool := false
  /-- Apply constant folding to each emitted equation. -/
  optimize : Bool := false
  /-- Optional top-level VHDL generic associations. -/
  genericMap : Option String := none
  /-- An absent path or a dash directs the module to standard output. -/
  output : Option String := none

/-- Validate hierarchy, encoding and output options for Verilog export. -/
private def parseSynth (top : String) (args : List String) : Except String (Arguments × SynthOptions) := do
  let parsed ← arguments top args ["--dont-touch", "--flatten", "--generic-map", "--output"]
    ["--hierarchical", "--one-hot", "--optimize"] ["--dont-touch", "--flatten"]
  let mut options : SynthOptions := {}
  for (flag, arg) in parsed.flags do
    match flag with
    | "--dont-touch" => options := {options with dontTouch := options.dontTouch.push arg}
    | "--flatten" => options := {options with flatten := options.flatten.push arg}
    | "--generic-map" => options := {options with genericMap := some arg}
    | "--output" => options := {options with output := some arg}
    | "--hierarchical" => options := {options with hierarchical := true}
    | "--one-hot" => options := {options with oneHot := true}
    | "--optimize" => options := {options with optimize := true}
    | _ => throw s!"unknown synthesis option '{flag}'"
  return (parsed, options)

/-- Separate invalid designs from destination errors and keep stdout clean. -/
private def runSynth (args : Arguments) (options : SynthOptions) : IO UInt32 := do
  let text ← try
    let files ← args.read
    IO.ofExcept (CircuitIR.Netlist.synthesizeFiles files args.top options.genericMap
      options.hierarchical options.optimize (if options.oneHot then .oneHot else .binary)
      options.flatten.toList options.dontTouch.toList)
  catch e =>
    IO.eprintln s!"synthesis: {e}"
    return 3
  try
    writeOutput (options.output.getD "-") text
    return 0
  catch e =>
    IO.eprintln s!"output: {e}"
    return 4

/-- Keep machine-readable standard output free of tables and progress text.
A test failure still exports its trace for inspection in CI. -/
private def runSimulation (args : Arguments) (options : Options) : IO UInt32 := do
  let (files, limits) ← try
    let files ← args.read
    let records ← match options.textInput with
      | none => pure #[]
      | some path => IO.FS.lines path
    let named ← options.readFiles.mapM fun (name, path) => do
      return (name, (← IO.FS.lines path).toList)
    pure (files, {options.limits with inputLines := records.toList, files := Simulation.Files.ofText named})
  catch e =>
    IO.eprintln s!"input: {e}"
    return 3
  let trace ← match simulate files args.top limits options.strictBounds options.genericMap with
    | .ok trace => pure trace
    | .error message =>
      IO.eprintln message
      return 3
  try
    if options.json != some "-" && options.vcd != some "-" then printTable files trace
    if let some path := options.json then writeOutput path trace.jsonText
    if let some path := options.vcd then writeOutput path (← IO.ofExcept trace.toVcd)
    for (name, path) in options.writeFiles do
      let lines ← IO.ofExcept (trace.textFile name)
      writeOutput path (String.join (lines.toList.map (· ++ "\n")))
    return exitCode trace
  catch e =>
    IO.eprintln s!"output: {e}"
    return 4

/-- Report command syntax errors consistently before performing any I/O. -/
private def dispatch (parsed : Except String α) (run : α → IO UInt32) : IO UInt32 := do
  match parsed with
  | .ok options => run options
  | .error message =>
    IO.eprintln s!"{message}\n{usage}"
    return 2

/-- Dispatch evaluation, synthesis and simulation. Usage errors return status two. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["eval", "--help"] | ["simulate", "--help"] | ["synth", "--help"] =>
    IO.println usage
    return 0
  | "eval" :: top :: bits :: rest =>
    dispatch (arguments top rest [] []) fun parsed => do
      try
        let circuit ← IO.ofExcept (CircuitIR.Hardware.compile (← parsed.read) parsed.top)
        IO.println (← IO.ofExcept (circuit.eval bits))
        return 0
      catch error =>
        IO.eprintln error
        return 1
  | "synth" :: top :: rest => dispatch (parseSynth top rest) fun (parsed, opts) => runSynth parsed opts
  | "simulate" :: top :: rest =>
    dispatch (parseOptions top rest) fun (parsed, opts) => runSimulation parsed opts
  | _ =>
    IO.eprintln usage
    return 2
