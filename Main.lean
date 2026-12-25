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
  leanvhdl eval TOP BITS FILE [FILE ...]
  leanvhdl synth TOP [--hierarchical] [--flatten PATH] [--dont-touch PATH] [--optimize] [--one-hot] [--generic-map LIST] [-o PATH] FILE [FILE ...]
  leanvhdl simulate TOP [OPTIONS] FILE [FILE ...]

Evaluation:
  Binary inputs use 0 and 1. Resolved circuits accept IEEE levels.
  Each INOUT takes an external drive (. for absent) and returns its resolved value.

Synthesis options:
  Resolved buses support flat export with default options.
  --hierarchical         Preserve entity boundaries and share matching modules
  --flatten PATH         Inline one instance in a hierarchy (repeatable)
  --dont-touch PATH      Preserve one subtree (repeatable), or '*' for all
  --optimize             Simplify logic, share expressions and prune unused gates
  -o, --output PATH      Create a new Verilog file (default - for standard output)
  --generic-map LIST     VHDL associations for the top entity
  --                     Treat all remaining arguments as filenames

Simulation options:
  --until TIME           Include all updates through TIME, e.g. 12.5ns
  --strict-bounds        Reject statically provable runtime bounds failures during analysis
  --generic-map LIST     VHDL associations for the top entity, e.g. t => bit, n => 4
  --max-statements N     Process instruction budget per activation (default 10000)
  --stop-severity LEVEL  note, warning, error, failure (default), or none
  --input PATH           Supply records for STD.TEXTIO.INPUT
  --read-file NAME=PATH  Supply a named TEXT file (repeatable)
  --write-file NAME=PATH Save a named TEXT file at a new path (repeatable)
  --vcd PATH             Save settled values to a new VCD file
  --json PATH            Save the full run to a new JSON file
  --                     Treat all remaining arguments as filenames

Use - for one output path to stream that format instead of the terminal table."

/-- File order determines visibility and source indices in exported results. -/
private structure Options where
  /-- Native scheduler limits and diagnostic policy. -/
  limits : Simulation.Limits := {}
  /-- Match a compiler run that promotes known bounds warnings to errors. -/
  strictBounds : Bool := false
  /-- VHDL associations in the top entity’s context. -/
  genericMap : Option String := none
  /-- Input paths in dependency order. -/
  inputs : Array System.FilePath := #[]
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

/-- Accept options before or after files. Reject ambiguous invocations before
opening any input or output, including two formats on standard output. -/
private def parseOptions (args : List String) : Except String Options := do
  let mut options : Options := {}
  let mut seen := []
  let mut positional := false
  let mut pending : Option String := none
  for arg in args do
    if let some flag := pending then
      if arg.isEmpty || arg.startsWith "--" then throw s!"missing value for {flag}"
      match flag with
      | "--until" =>
        let some t := Duration.parse? arg
          | throw s!"invalid duration '{arg}', expected whole femtoseconds, e.g. 12.5ns"
        options := {options with limits.untilFs := some t.timeFs}
      | "--generic-map" => options := {options with genericMap := some arg}
      | "--max-statements" =>
        let some n := arg.toNat? | throw "expected a positive instruction budget"
        if n == 0 then throw "expected a positive instruction budget"
        options := {options with limits.maxStatements := n}
      | "--stop-severity" =>
        options := {options with limits.stopSeverity := ← parseSeverity arg}
      | "--read-file" => options := {options with readFiles := ← addMapping options.readFiles arg}
      | "--write-file" => options := {options with writeFiles := ← addMapping options.writeFiles arg}
      | "--input" => options := {options with textInput := some arg}
      | "--json" => options := {options with json := some arg}
      | _ => options := {options with vcd := some arg}
      pending := none
    else if positional || !arg.startsWith "-" then
      options := {options with inputs := options.inputs.push arg}
    else if arg == "--" then
      positional := true
    else
      unless ["--strict-bounds", "--generic-map", "--until", "--max-statements", "--stop-severity", "--input", "--read-file", "--write-file", "--vcd", "--json"].contains arg do
        throw s!"unknown simulation option '{arg}'"
      if seen.contains arg && !["--read-file", "--write-file"].contains arg then throw s!"duplicate option {arg}"
      seen := arg :: seen
      if arg == "--strict-bounds" then
        options := {options with strictBounds := true}
      else pending := some arg
  if let some flag := pending then throw s!"missing value for {flag}"
  if options.inputs.isEmpty then throw "expected at least one VHDL file"
  if options.vcd.isSome && options.vcd == options.json then
    throw "VCD and JSON must have different destinations"
  return options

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
private def simulate (files : List SourceFile) (top : String) (limits : Simulation.Limits)
    (strictBounds : Bool) (genericMap : Option String) :
    Except String Simulation.Trace := do
  let describe := fun (stage : String) (errors : Diagnostics) =>
    let reason := if errors.any (·.code == .unsupported) then " (unsupported)" else ""
    s!"{stage}{reason}: {SourceFile.formatDiagnostics files top errors}"
  let mapping := genericMap.map fun actuals => {entity := top, actuals : Units.RootMap}
  let program ← (Semantic.Concurrent.analyzeFilesWithBounds files strictBounds mapping).mapError
    (describe "analysis")
  let prepared ← (Simulation.prepare program {entity := top} limits).mapError (describe "elaboration")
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
  /-- Input units in VHDL analysis order. -/
  inputs : Array System.FilePath := #[]
  /-- Optional top-level VHDL generic associations. -/
  genericMap : Option String := none
  /-- An absent path or a dash directs the module to standard output. -/
  output : Option String := none

/-- Accept options on either side of the sources, including paths after `--`. -/
private def parseSynth (args : List String) : Except String SynthOptions := do
  let mut options : SynthOptions := {}
  let mut pending := none
  let mut positional := false
  for arg in args do
    if let some flag := pending then
      if arg.isEmpty || arg.startsWith "--" || arg == "-o" then throw s!"missing value for {flag}"
      if flag == "--dont-touch" then
        options := {options with dontTouch := options.dontTouch.push arg}
      else if flag == "--flatten" then
        options := {options with flatten := options.flatten.push arg}
      else if flag == "--generic-map" then
        options := {options with genericMap := some arg}
      else options := {options with output := some arg}
      pending := none
    else if positional || !arg.startsWith "-" then
      options := {options with inputs := options.inputs.push arg}
    else if arg == "--" then positional := true
    else if arg == "--flatten" || arg == "--dont-touch" then pending := some arg
    else if arg == "--hierarchical" then
      if options.hierarchical then throw "duplicate hierarchy option"
      options := {options with hierarchical := true}
    else if arg == "--one-hot" then
      if options.oneHot then throw "duplicate state encoding option"
      options := {options with oneHot := true}
    else if arg == "--optimize" then
      if options.optimize then throw "duplicate optimization option"
      options := {options with optimize := true}
    else if arg == "-o" || arg == "--output" then
      if options.output.isSome then throw "duplicate output option"
      pending := some arg
    else if arg == "--generic-map" then
      if options.genericMap.isSome then throw "duplicate generic map"
      pending := some arg
    else throw s!"unknown synthesis option '{arg}'"
  if let some flag := pending then throw s!"missing value for {flag}"
  if options.inputs.isEmpty then throw "expected at least one VHDL file"
  return options

/-- Separate invalid designs from destination errors and keep stdout clean. -/
private def runSynth (top : String) (options : SynthOptions) : IO UInt32 := do
  let text ← try
    let files ← options.inputs.toList.mapM fun path => SourceFile.read path
    IO.ofExcept (CircuitIR.Netlist.synthesizeFiles files {entity := top} options.genericMap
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
private def runSimulation (top : String) (options : Options) : IO UInt32 := do
  let (files, limits) ← try
    let files ← options.inputs.toList.mapM fun path => SourceFile.read path
    let records ← match options.textInput with
      | none => pure #[]
      | some path => IO.FS.lines path
    let named ← options.readFiles.mapM fun (name, path) => do
      return (name, (← IO.FS.lines path).toList)
    pure (files, {options.limits with inputLines := records.toList, files := Simulation.Files.ofText named})
  catch e =>
    IO.eprintln s!"input: {e}"
    return 3
  let trace ← match simulate files top limits options.strictBounds options.genericMap with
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

/-- Dispatch evaluation, synthesis and simulation. Usage errors return status two. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["simulate", "--help"] | ["synth", "--help"] =>
    IO.println usage
    return 0
  | "eval" :: top :: bits :: file :: rest =>
    try
      let paths := (file :: rest).map System.FilePath.mk
      let files ← paths.mapM fun path => ResolvedCore.SourceFile.read path
      let circuit ← IO.ofExcept (CircuitIR.Hardware.compile files {entity := top})
      IO.println (← IO.ofExcept (circuit.eval bits))
      return 0
    catch error =>
      IO.eprintln error
      return 1
  | "synth" :: top :: rest =>
    if top.isEmpty || top.startsWith "-" then
      IO.eprintln s!"expected a top entity after synth\n{usage}"
      return 2
    match parseSynth rest with
    | .ok options => runSynth top options
    | .error message =>
      IO.eprintln s!"{message}\n{usage}"
      return 2
  | "simulate" :: top :: rest =>
    if top.isEmpty || top.startsWith "-" then
      IO.eprintln s!"expected a top entity after simulate\n{usage}"
      return 2
    match parseOptions rest with
    | .ok options => runSimulation top options
    | .error message =>
      IO.eprintln s!"{message}\n{usage}"
      return 2
  | _ =>
    IO.eprintln usage
    return 2
