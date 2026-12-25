/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Bindings
import LeanVHDL.Standard.TextFields

/-!
# TEXTIO destination bounds during simulation

A read prepares the OUT parameter using the selected element type and
the length of the captured destination. Field conversion itself is shared
with the elaborator in the standard library.
-/

namespace LeanVHDL.Simulation.TextIO

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic Compiler

/-- READ initializes its OUT formal from the formal subtype. The actual
supplies only the length, which can change on each call to a slice. -/
def outputDefault (ctx : Context) (value : Expr) :
    Result (CapturedVariable → Runtime Value) := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let type := library.types[value.type.index]!
  let element := match type.shape with
    | .array [_] sid => some sid
    | _ => none
  let subtype ← Concurrent.specialize design ctx.owner (element.getD type.firstSubtype)
  let some initial ← Concurrent.initialDefault design ctx.owner subtype
    | errorAt value.origin .unsupported "READ requires a definite destination"
  if element.isNone then return fun _ => pure initial
  return fun destination => do
    let .array items ← destination.load
      | errorAt value.origin .invalidCore "READ expected an array destination"
    return .array (List.replicate items.length initial)

end LeanVHDL.Simulation.TextIO
