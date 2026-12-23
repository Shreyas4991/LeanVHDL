/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Widgets.Netlist.Svg
import LeanVHDL.Widgets.Navigation
import ProofWidgets.Component.Basic

/-!
# Infoview access to schematic sheets and SVG export

The Lean server keeps the compiled diagram and editor source maps.
Opening a module requests just one sheet. Saving uses the same server-side
drawing and a new file beside the current Lean document. No active editor
or filesystem access is needed to construct a graph or render its SVG.
-/

namespace LeanVHDL.Widgets.Netlist

open Lean Lean.Server CircuitIR.Netlist.Schematic

/-- State owned by one elaborated command, independent of the current selection. -/
structure Session where
  /-- Both versions of each retained instance. -/
  diagram : Diagram
  /-- Quoted and included files in compiler input order. -/
  documents : Array (Option SourceDocument) := #[]
  deriving TypeName

/-- Lightweight entry for the hierarchy selector. -/
structure Entry where
  /-- Instance number shared by the two views. -/
  id : Nat
  /-- Nearest retained enclosing module. -/
  parent : Option Nat
  /-- Instance path, including any generate indices. -/
  path : String
  /-- Name of the instantiated entity. -/
  entity : String
  /-- Whether the complete instance is protected. -/
  kept : Bool
  deriving ToJson, FromJson

/-- Navigation and inspection data associated with a drawn node. -/
structure Inspector where
  /-- Primitive or port name. -/
  title : String
  /-- Full hierarchical name. -/
  path : String
  /-- Operation-specific information. -/
  detail : String
  /-- Protection flag for this driver. -/
  kept : Bool
  /-- Original or optimized equation status. -/
  change : String
  /-- Destination when entering a module. -/
  child : Option Nat
  /-- Editor target of the assignment or declaration. -/
  location : Option Lsp.Location
  /-- Global output wire numbers, or the input number for an output port. -/
  nets : Array Nat
  deriving ToJson, FromJson

/-- Edge labels and endpoint identities for traversal and wire selection. -/
structure Connection where
  /-- Source symbol on this sheet. -/
  driver : Nat
  /-- Destination symbol on this sheet. -/
  sink : Nat
  /-- Wire ID on this sheet. -/
  net : Nat
  /-- Source and destination pin roles. -/
  label : String
  deriving ToJson, FromJson

/-- Contents loaded when the user enters a module or switches views. -/
structure View where
  /-- Complete drawing at natural scale. -/
  svg : String
  /-- Inspector entries indexed by SVG node number. -/
  nodes : Array Inspector
  /-- Connections indexed by SVG wire number. -/
  wires : Array Connection
  deriving ToJson, FromJson

/-- Pick out a particular identifier in a port declaration shared by several names. -/
private def location? (session : Session) (node : Node) : Option Lsp.Location := do
  let doc ← session.documents[node.origin.source]?.join
  let span ← node.origin.span
  let target := if node.symbol matches .input | .output then
      doc.names.getD (span.start,node.detail) span
    else span
  doc.spanLocation? target

/-- Derive the selection metadata from the same nodes as the SVG. -/
private def inspect (session : Session) (node : Node) : Inspector :=
  let change := match node.change with
    | .same => ""
    | .removed => "Removed"
    | .rewritten => "Changed"
  let pins := if node.outputs.isEmpty then node.inputs else node.outputs
  {title := node.title, path := node.path, detail := node.detail, kept := node.kept,
   change, child := node.child, location := location? session node, nets := pins.map (·.wire)}

/-- Read a retained sheet by instance identity, never by display name. -/
def Session.sheet? (session : Session) (id : Nat) (optimized : Bool) : Option Sheet :=
  let sheets := if optimized then session.diagram.optimized else session.diagram.original
  sheets.find? (·.id == id)

/-- Generate the SVG and its interaction data for the same graph revision. -/
def Session.view (session : Session) (sheet : Sheet) : View :=
  let wires := sheet.wires.map fun e =>
    let a := sheet.nodes[e.driver]!.outputs[e.output]!
    let b := sheet.nodes[e.sink]!.inputs[e.input]!
    Connection.mk e.driver e.sink a.wire (a.label ++ " → " ++ b.label)
  {svg := renderSvg sheet, nodes := sheet.nodes.map (inspect session), wires}

/-- Complete module list available before any drawing has been requested. -/
def Session.entries (session : Session) : Array Entry :=
  session.diagram.original.reverse.map fun s => ⟨s.id,s.parent,s.path,s.entity,s.kept⟩

/-- The selected instance and variant of a previously checked command. -/
structure Request where
  /-- Unforgeable server-side reference to the diagram. -/
  source : WithRpcRef Session
  /-- Selected instance. -/
  id : Nat
  /-- Use optimized equations. -/
  optimized : Bool
  deriving RpcEncodable

/-- Fetch one schematic without rerunning synthesis. -/
@[server_rpc_method]
def loadSheet (request : Request) : RequestM (RequestTask View) :=
  RequestM.asTask do
    let session := request.source.val
    let some sheet := session.sheet? request.id request.optimized
      | throw (.invalidParams "Unknown schematic instance.")
    return session.view sheet

/-- A request for a new file, with neither a path nor client-provided markup. -/
structure SaveRequest where
  /-- Sheet to render in full, regardless of pan or zoom. -/
  sheet : Request
  /-- Filename without a path or extension. -/
  stem : String
  deriving RpcEncodable

/-- Save only a freshly rendered diagram. Exclusive creation protects existing files. -/
def saveSvg (sheet : Sheet) (directory : System.FilePath) (stem : String) : IO String := do
  unless !stem.isEmpty && stem.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') do
    throw (IO.userError "Use a name with letters, digits, underscores or hyphens.")
  let path := directory / (stem ++ ".svg")
  let contents := renderSvg sheet
  try
    IO.FS.withFile path .writeNew fun file => do
      file.putStrLn contents
      file.flush
  catch e =>
    if let .alreadyExists .. := e then throw (IO.userError s!"{path} already exists.")
    throw e
  return path.toString

/-- Export the current sheet beside the Lean file containing the command. -/
@[server_rpc_method]
def saveSheet (request : SaveRequest) : RequestM (RequestTask String) :=
  RequestM.asTask do
    let some sheet := request.sheet.source.val.sheet? request.sheet.id request.sheet.optimized
      | throw (.invalidParams "Unknown schematic instance.")
    let doc ← RequestM.readDoc
    let some dir := (System.Uri.fileUriToPath? doc.meta.uri).bind (·.parent)
      | throw (.invalidParams "Save the Lean document before exporting a diagram.")
    match ← (saveSvg sheet dir request.stem).toBaseIO with
    | .ok path => return path
    | .error e => throw (.internalError e.toString)

end LeanVHDL.Widgets.Netlist
