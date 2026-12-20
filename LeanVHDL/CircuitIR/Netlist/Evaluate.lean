/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: Shreyas Srinivas
-/

import LeanVHDL.CircuitIR.Netlist.Generate
import LeanVHDL.CircuitIR.Netlist.Circuit
import LeanVHDL.ResolvedCore.Source

/-!
# Evaluating combinational VHDL designs

The file evaluator elaborates a top entity from VHDL sources and applies binary input
vectors to its extracted Boolean program. Callers can compile once and evaluate many
vectors. Each result describes the settled outputs with no timing information.
-/

namespace LeanVHDL.CircuitIR.Netlist

open ResolvedCore

/-- Apply one binary vector in flattened port order and return the outputs in the same
order. A top with no inputs accepts the empty string. -/
def Program.evalBits (p : Program) (input : String) : Except String String := do
  let bits := input.toList.toArray
  unless bits.all (fun c => c == '0' || c == '1') do
    throw "input vector must contain only 0 and 1"
  if width : bits.size = p.inputs.size then
    let values := p.eval (fun i => bits[i.val]'(width.symm ▸ i.isLt) == '1')
    return String.ofList ((List.finRange p.outputs.size).map
      (fun i => if values i then '1' else '0'))
  else
    throw s!"expected {p.inputs.size} input bits, received {bits.size}"

/-- Read design files into WORK in the given order and extract the selected top.
Report unsupported constructs and elaboration errors before evaluating any inputs. -/
def compilePaths (paths : List System.FilePath) (top : Semantic.Concurrent.Top) : IO Checked := do
  let files ← paths.mapM fun path => SourceFile.read path
  match compileFiles files top with
  | .ok checked => return checked
  | .error errors =>
    let messages := errors.map fun d =>
      match files[d.origin.source]?, d.origin.span with
      | some file, some span =>
        let detail : VHDLFrontEnd.Diagnostic := {offset := span.start, message := d.message}
        s!"{file.name}:{detail.format file.tree.source}"
      | _, _ => s!"{top.entity}: {d.message}"
    throw (IO.userError (String.intercalate "\n" messages))

end LeanVHDL.CircuitIR.Netlist
