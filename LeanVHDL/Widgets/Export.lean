/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Json
import LeanVHDL.Simulation.Vcd
import ProofWidgets.Component.Basic

/-!
# Saving simulation results from the Infoview

The Lean server retains the original trace behind a widget reference. A save
request chooses a filename and a format. The server renders the complete run
on demand and creates a new file beside the editor document. Changing the
viewport or filtering the displayed signals never changes the saved data.
-/

namespace LeanVHDL.Widgets

open Lean Lean.Server

deriving instance TypeName for Simulation.Trace

/-- An explicit save action. The client cannot choose a directory or provide file contents. -/
structure ExportRequest where
  /-- Server reference to the complete run, including signals outside the viewer. -/
  source : WithRpcRef Simulation.Trace
  /-- File stem without a path or extension. -/
  stem : String
  /-- Lowercase extension selected by the toolbar button, `vcd` or `json`. -/
  format : String
  deriving RpcEncodable

/-- Render before opening the file. Exclusive creation protects existing
files even when two editor windows issue the same request concurrently. -/
def ExportRequest.save (request : ExportRequest) (directory : System.FilePath) : IO String := do
  let stem := request.stem
  unless !stem.isEmpty && stem.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') do
    throw (IO.userError "Use a name with letters, digits, underscores or hyphens.")
  let trace := request.source.val
  let contents ← match request.format with
    | "vcd" => IO.ofExcept trace.toVcd
    | "json" => pure trace.jsonText
    | _ => throw (IO.userError "Choose VCD or JSON.")
  let path := directory / (stem ++ "." ++ request.format)
  try
    IO.FS.withFile path .writeNew fun file => do
      file.putStr contents
      file.flush
  catch e =>
    if let .alreadyExists .. := e then
      throw (IO.userError s!"{path} already exists. Choose a different name.")
    throw e
  return path.toString

/-- Resolve the destination from the open Lean document, even when the design
was imported from a different module. Return the path for the toolbar. -/
@[server_rpc_method]
def saveTrace (request : ExportRequest) : RequestM (RequestTask String) :=
  RequestM.asTask do
    let doc ← RequestM.readDoc
    let some directory := (System.Uri.fileUriToPath? doc.meta.uri).bind (·.parent)
      | throw (.invalidParams "Save the Lean document before exporting a trace.")
    let result ← (request.save directory).toBaseIO
    match result with
    | .ok path => return path
    | .error e => throw (.internalError e.toString)

end LeanVHDL.Widgets
