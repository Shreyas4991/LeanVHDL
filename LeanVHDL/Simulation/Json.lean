/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Basic

/-!
# Machine-readable simulation results

A JSON trace keeps initial values, every update in delta order, process messages
and the reason the run ended. Object IDs join events to declarations even when
several instances use the same local name. Times and exact numeric signal values
use strings so consumers can read them without floating-point rounding.
-/

namespace LeanVHDL.Simulation

open Lean (Json toJson)
open ResolvedCore.Semantic

/-- Preserve instants without merging delta cycles or quiet process wake-ups. -/
private def instantJson (instant : Instant) : Json :=
  Json.mkObj [("timeFs", toString instant.timeFs), ("delta", toJson instant.delta)]

/-- UTF-8 byte offsets are relative to the source with the given input index. -/
private def originJson (origin : ResolvedCore.Origin) : Json :=
  let span := origin.span.map fun s =>
    Json.mkObj [("start", toJson s.start), ("stop", toJson s.stop)]
  Json.mkObj [("source", toJson origin.source), ("span", toJson span)]

/-- Encode enumeration positions as indices into the signal's literal table.
An array retains declaration order. Records retain their field boundaries. -/
private def valueJson : Value → Json
  | .number n => .str (toString n)
  | .enumeration i => toJson i
  | .array elements => .arr (elements.map valueJson).toArray
  | .record fields => Json.mkObj [("fields", .arr (fields.map valueJson).toArray)]
  | .pointer address => Json.mkObj [("address", toJson address)]
  | .null_ => .null

/-- Positions address the native JSON tree. Suffixes retain the VHDL
field names and indices used by the viewer, independent of array direction. -/
private def partJson (part : SignalPart) : Json :=
  Json.mkObj [
    ("suffix", part.suffix), ("positions", toJson part.positions),
    ("type", toJson part.type.template.index), ("owner", toJson (part.type.owner.map (·.index))),
    ("literals", toJson part.literals), ("vectorRange", toJson part.vectorRange)]

/-- A signal carries the metadata needed to decode all of its sparse changes. -/
private def signalJson (signal : Signal) : Json :=
  Json.mkObj <| [
    ("object", toJson signal.object.index), ("name", signal.name), ("path", signal.path),
    ("hierarchy", toJson signal.hierarchy), ("origin", originJson signal.origin),
    ("type", toJson signal.type.template.index),
    ("owner", toJson (signal.type.owner.map (·.index))),
    ("literals", toJson signal.literals), ("vectorRange", toJson signal.vectorRange),
    ("initial", valueJson signal.initial)] ++
    (signal.parts.map fun parts => [("parts", Json.arr (parts.map partJson))]).getD []

/-- Preserve statement identity separately from the calling process. -/
private def messageJson (message : Message) : Json :=
  Json.mkObj [
    ("instant", instantJson message.instant), ("process", toJson (message.process.map (·.index))),
    ("path", message.path), ("origin", originJson message.origin),
    ("kind", toString message.kind), ("severity", toString message.severity),
    ("text", message.text)]

/-- Keep completion separate from assertion severity and from the optional
integer supplied by an explicit STD.ENV call. -/
private def completionJson (completion : Completion) : Json :=
  let kind := match completion with
    | .active => "active"
    | .quiescent => "quiescent"
    | .timeLimit => "timeLimit"
    | .severityLimit => "severityLimit"
    | .stopped _ => "stopped"
    | .finished _ => "finished"
  let request := completion.exitRequest?.map fun r =>
    Json.mkObj [
      ("instant", instantJson r.instant), ("status", toJson r.status),
      ("process", toJson r.process.index), ("path", r.path), ("origin", originJson r.origin)]
  Json.mkObj [("kind", kind), ("request", toJson request)]

/-- Export the full native trace, including every same-time transition.
The first instant is initialization and the last is the observation boundary. -/
def Trace.toJson (trace : Trace) : Json :=
  let events := trace.events.map fun e =>
    Json.mkObj [
      ("instant", instantJson ⟨e.timeFs, e.delta⟩),
      ("object", Lean.toJson e.object.index), ("value", valueJson e.value)]
  Json.mkObj [
    ("version", Lean.toJson 1), ("completion", completionJson trace.completion),
    ("hasErrors", Lean.toJson trace.hasErrors), ("instants", .arr (trace.instants.map instantJson)),
    ("signals", .arr (trace.signals.map signalJson)), ("events", .arr events),
    ("messages", .arr (trace.messages.map messageJson)),
    ("outputLines", Lean.toJson trace.outputLines),
    ("files", Json.mkObj (trace.files.map fun (name, values) => (name, .arr (values.map valueJson))))]

instance : Lean.ToJson Trace := ⟨Trace.toJson⟩

/-- Render one compact JSON document terminated by a newline. -/
def Trace.jsonText (trace : Trace) : String :=
  trace.toJson.compress ++ "\n"

/-- Write a single JSON document with a trailing newline to the specified file. -/
def Trace.writeJson (trace : Trace) (path : System.FilePath) : IO Unit :=
  IO.FS.writeFile path trace.jsonText

end LeanVHDL.Simulation
