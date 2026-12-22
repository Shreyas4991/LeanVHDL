/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.CircuitIR.Netlist.Generate
import LeanVHDL.CircuitIR.Netlist.Routing
import LeanVHDL.CircuitIR.Netlist.Optimize
import LeanVHDL.ResolvedCore.Source

/-!
# Evaluating combinational VHDL designs

The file evaluator elaborates a top entity from VHDL sources and applies binary input
vectors to its extracted Boolean program. Callers can compile once and evaluate many
vectors. Each result describes the settled outputs with no timing information.
-/

namespace LeanVHDL.CircuitIR.Netlist

open ResolvedCore

/-- Evaluate one gate and update its target net, preserving every other net. -/
def Gate.eval (g : Gate n) (values : Fin n → Bool) : Fin n → Bool :=
  let output := g.expression.eval (fun pin => values (g.expression.net pin))
  fun net => if net = g.target then output else values net

/-- Compute the settled Boolean outputs. As with other total Boolean models,
the caller must establish that all evaluated divisors are nonzero. -/
def Program.eval (p : Program) (input : p.inputSignature.Bundle) : p.outputSignature.Bundle :=
  let initial := p.initialize.apply input
  let final := p.gates.foldl (fun values g => g.eval values) initial
  p.project.apply final

/-- Apply a binary vector and propagate undefined results such as division by
zero as X. A top with no inputs accepts the empty string. -/
def Program.evalBits (p : Program) (input : String) : Except String String := do
  let bits := input.toList.toArray
  unless bits.all (fun c => c == '0' || c == '1') do
    throw "input vector must contain only 0 and 1"
  unless bits.size == p.inputs.size do
    throw s!"expected {p.inputs.size} input bits, received {bits.size}"
  let mut pins : Array Formula.Bit := Array.replicate p.nets.size none
  for (i,b) in p.seeds do pins := pins.set! i.val (some b)
  for port in p.inputs, bit in bits do pins := pins.set! port.net.val (some (bit == '1'))
  for g in p.gates do
    let value := Formula.sample pins g.expression
    pins := pins.set! g.target.val value
  return String.ofList (p.outputs.toList.map fun port =>
    match pins[port.net.val]! with
    | none => 'X'
    | some b => if b then '1' else '0')

/-- Compile parsed sources with the same location-aware errors for embedded designs
and files read by the CLI. -/
def compileSources (files : List SourceFile) (top : Semantic.Concurrent.Top) :
    Except String Checked :=
  (compileFiles files top).mapError (SourceFile.formatDiagnostics files top.entity)

/-- Read design files into WORK in the given order and extract the selected top.
Report unsupported constructs and elaboration errors before evaluating any inputs. -/
def compilePaths (paths : List System.FilePath) (top : Semantic.Concurrent.Top) : IO Checked := do
  let files ← paths.mapM fun path => SourceFile.read path
  IO.ofExcept (compileSources files top)

end LeanVHDL.CircuitIR.Netlist
