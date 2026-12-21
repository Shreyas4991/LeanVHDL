/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Units
import LeanVHDL.ResolvedCore.SourceView
import LeanVHDL.Standard.Scalar

/-!
# Standard package declarations

The index reads STD.STANDARD from its VHDL quotation. This module supplies
the separate STD.ENV and IEEE interfaces and the predefined edge functions
that the generated STANDARD snapshot omits.
-/

namespace LeanVHDL.ResolvedCore

open Names

/-- Install the remaining interface-only packages before collecting source headers. -/
def Standard.install (index : Units.Index) : Result Units.Index := do
  let mut names := index.names
  let mut external := index.externalPackages
  let mut packages : List (String × ScopeId) := []
  for package in Standard.packages.push ⟨"std.env", false⟩ do
    if package.name == "std.standard" then continue
    let [library, name] := package.name.splitOn "." | errorAt {} .invalidCore "invalid prelude package name"
    let some lib := index.libraries.find? (fun l => l.name.key == library)
      | errorAt {} .unknownLibrary s!"missing built-in library '{library}'"
    let (id, env) ← names.declare lib.scope (.identifier (.basic name)) .package_
    let (scope, env) ← env.openScope .package_ ⟨0⟩
    names ← env.setMemberScope id scope
    packages := packages ++ [(package.name, scope)]
    external := external ++ [id]
  let some (_, environmentScope) := packages.find? (fun (name,_) => name == "std.env") | errorAt {} .invalidCore "missing environment package"
  for name in ["finish","stop"] do
    for parameters in [[],[Standard.integer]] do
      let (_, env) ← names.declare environmentScope (.identifier (.basic name)) .procedure {} (.resolved {parameters,result := none})
      names := env
  let some (_, scope) := packages.find? (fun (n, _) => n == "ieee.std_logic_1164")
    | errorAt {} .invalidCore "missing IEEE logic package"
  for (name, kind) in [("std_ulogic", DeclKind.type_), ("std_logic", .subtype_),
      ("std_ulogic_vector", .type_), ("std_logic_vector", .subtype_)] do
    let (_, env) ← names.declare scope (.identifier (.basic name)) kind
    names := env
  for subprogram in Standard.subprograms do
    if subprogram.packageName != "ieee.std_logic_1164" then continue
    let name := if ["not", "and", "nand", "or", "nor", "xor", "xnor", "=", "/=", "<", "<=", ">", ">=", "+", "-", "*", "/"].contains subprogram.name
      then Designator.operatorSymbol subprogram.name else .identifier (.basic subprogram.name)
    let (_, env) ← names.declare scope name .function_ {} (.resolved {
      parameters := subprogram.parameters.map (·.type), result := some subprogram.result})
    names := env
  let scalar := Standard.logic
  let vector := Standard.logicVector
  for op in ["<", "<=", ">", ">="] do
    let (_, env) ← names.declare scope (.operatorSymbol op) .function_ {}
      (.resolved {parameters := [scalar, scalar], result := some Standard.boolean})
    names := env
  for op in ["=", "/=", "<", "<=", ">", ">=", "and", "or", "xor", "xnor", "nand", "nor", "not"] do
    let result := if ["=", "/=", "<", "<=", ">", ">="].contains op then Standard.boolean else vector
    let parameters := if op == "not" then [vector] else [vector, vector]
    let (_, env) ← names.declare scope (.operatorSymbol op) .function_ {}
      (.resolved {parameters, result := some result})
    names := env
  for parameters in [[vector, vector], [vector, scalar], [scalar, vector], [scalar, scalar]] do
    let (_, env) ← names.declare scope (.operatorSymbol "&") .function_ {}
      (.resolved {parameters, result := some vector})
    names := env
  for value in Logic.all do
    let (_, env) ← names.declare scope (.characterLiteral value.toChar) .enumerationLiteral {}
      (.resolved {result := some scalar})
    names := env
  return {index with names, externalPackages := external}

/-- Complete the source package with the predefined scalar edge overloads. -/
def Standard.installEdges (env : Environment) (scope : ScopeId) : Result Environment := do
  let mut names := env
  for edge in ["rising_edge", "falling_edge"] do
    for type in [Standard.bit, Standard.boolean] do
      let (_, updated) ← names.declare scope (.identifier (.basic edge)) .function_ {}
        (.resolved {parameters := [type], result := some Standard.boolean})
      names := updated
  return names

end LeanVHDL.ResolvedCore
