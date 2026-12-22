/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Bindings

/-!
# Allocators and access operations

A qualified allocator initializes the designated object from a value.
A subtype allocator creates the default value of its concrete subtype.
The resulting access value carries identity across assignment and calls.
-/

namespace LeanVHDL.Simulation.Compiler

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

/-- Check the allocated subtype and the access type's designated subtype
before publishing the new address. Preserve open-array bounds. -/
def allocator (compile : CompileOperand) (ctx : Context) (e : Expr)
    (sid : SubtypeId) (initial : Option Expr) : Compile ReadOperand := do
  let design := ctx.kernel.design
  let .access target := design.program.behavior.library.types[e.type.index]!.shape
    | errorAt e.origin .invalidCore "allocator without an access type"
  let (_, bounds) ← compileSubtype (contents compile) ctx sid
  let (_, required) ← compileSubtype (contents compile) ctx target
  let load ← initial.mapM (compile ctx)
  return fun snapshot locals => do
    let subtype ← bounds snapshot locals
    let operand ← if let some load := load then load snapshot locals else do
      let some value ← Concurrent.initialDefault design ctx.owner subtype
        | errorAt e.origin .typeMismatch "allocator requires a definite subtype"
      pure ({value, indices := subtype.indices} : Operand)
    let concrete ← withBounds subtype operand.indices e.origin
    checkValue ctx concrete e.origin operand.value
    let expected ← withBounds (← required snapshot locals) concrete.indices e.origin
    checkValue ctx expected e.origin operand.value
    return {value := ← allocate {operand with indices := concrete.indices}}

/-- Release the designated variable and null only the actual passed to DEALLOCATE. -/
def dispose (read : CompileRead) (ctx : Context) (arg : Expr) : Compile Instruction := do
  let capture ← variableTarget read ctx arg
  let load ← read ctx arg
  return .store fun snapshot locals => do
    let write ← capture snapshot locals
    deallocate (← load snapshot locals) arg.origin
    write .null_ (← flushLocals locals)

end LeanVHDL.Simulation.Compiler
