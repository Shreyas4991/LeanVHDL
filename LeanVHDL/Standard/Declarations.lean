/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: Shreyas Srinivas
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Units
import LeanVHDL.ResolvedCore.SourceView
import LeanVHDL.Standard.Scalar

/-!
# Standard package declarations

The declaration index gets its predefined names from `Standard.install`. This step makes
types, literals, physical units and callable profiles visible in their package scopes so
that ordinary name lookup can find them.
-/

namespace LeanVHDL.ResolvedCore

open Names

/-- Populate the two built-in libraries before indexing user declarations. -/
def Standard.install (index : Units.Index) : Result Units.Index := do
  let mut names := index.names
  let mut external := index.externalPackages
  let mut packages : List (String × ScopeId) := []
  for package in Standard.packages.push ⟨"std.env", false⟩ do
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
  for subtype in Standard.subtypes do
    let package := Standard.packageFor subtype.base
    let some (_, scope) := packages.find? (fun (name, _) => name == package)
      | errorAt {} .invalidCore "missing prelude package"
    let kind := if ["boolean", "bit", "integer", "time", "std_ulogic"].contains subtype.name then DeclKind.type_ else .subtype_
    let (_, env) ← names.declare scope (.identifier (.basic subtype.name)) kind
    names := env
  for (package, name, kind) in [
      ("std.standard", "character", DeclKind.type_), ("std.standard", "real", .type_),
      ("std.standard", "string", .type_), ("std.standard", "bit_vector", .type_),
      ("std.standard", "severity_level", .type_), ("ieee.std_logic_1164", "std_ulogic_vector", .type_),
      ("ieee.std_logic_1164", "std_logic_vector", .subtype_)] do
    let some (_, scope) := packages.find? (fun (n, _) => n == package) | errorAt {} .invalidCore "missing package"
    let (_, env) ← names.declare scope (.identifier (.basic name)) kind
    names := env
  for subprogram in Standard.subprograms do
    let some (_, scope) := packages.find? (fun (name, _) => name == subprogram.packageName)
      | errorAt {} .invalidCore "missing prelude package"
    let name := if ["not", "and", "nand", "or", "nor", "xor", "xnor", "=", "/=", "<", "<=", ">", ">=", "+", "-", "*", "/"].contains subprogram.name
      then Designator.operatorSymbol subprogram.name else .identifier (.basic subprogram.name)
    let (_, env) ← names.declare scope name .function_ {} (.resolved {
      parameters := subprogram.parameters.map (·.type), result := some subprogram.result})
    names := env
  let mut extra : List (String × String × List TypeId × TypeId) := []
  for type in ([⟨6⟩, ⟨7⟩, ⟨8⟩, ⟨9⟩, ⟨5⟩, ⟨10⟩] : List TypeId) do
    let package := Standard.packageFor type
    for op in ["=", "/=", "<", "<=", ">", ">="] do extra := extra ++ [(package, op, [type,type], ⟨0⟩)]
  for type in ([⟨0⟩, ⟨1⟩, ⟨2⟩] : List TypeId) do
    let package := Standard.packageFor type
    for op in ["<", "<=", ">", ">="] do extra := extra ++ [(package, op, [type,type], ⟨0⟩)]
  for op in ["+", "-", "*", "/"] do extra := extra ++ [("std.standard", op, [⟨7⟩,⟨7⟩], ⟨7⟩)]
  for op in ["+", "-", "abs"] do extra := extra ++ [("std.standard", op, [⟨7⟩], ⟨7⟩)]
  extra := extra ++ [("std.standard", "abs", [⟨3⟩], ⟨3⟩), ("std.standard", "mod", [⟨3⟩,⟨3⟩], ⟨3⟩),
    ("std.standard", "rem", [⟨3⟩,⟨3⟩], ⟨3⟩), ("std.standard", "**", [⟨3⟩,⟨3⟩], ⟨3⟩),
    ("std.standard", "**", [⟨7⟩,⟨3⟩], ⟨7⟩)]
  for (type, element) in ([(⟨8⟩, ⟨6⟩), (⟨9⟩, ⟨1⟩), (⟨5⟩, ⟨2⟩)] : List (TypeId × TypeId)) do
    let package := Standard.packageFor type
    for args in [[type,type], [type,element], [element,type], [element,element]] do extra := extra ++ [(package,"&",args,type)]
    if type.index != 8 then
      for op in ["and", "or", "xor", "xnor", "nand", "nor"] do extra := extra ++ [(package,op,[type,type],type)]
      extra := extra ++ [(package,"not",[type],type)]
  for (package, op, parameters, result) in extra do
    let some (_, scope) := packages.find? (fun (name, _) => name == package) | errorAt {} .invalidCore "missing package"
    let (_, env) ← names.declare scope (.operatorSymbol op) .function_ {} (.resolved {parameters, result := some result})
    names := env
  for (package, type, literals) in [
      ("std.standard", Standard.boolean, [Designator.identifier (.basic "false"), .identifier (.basic "true")]),
      ("std.standard", Standard.bit, [.characterLiteral '0', .characterLiteral '1']),
      ("ieee.std_logic_1164", Standard.logic, Logic.all.map (fun l => Designator.characterLiteral l.toChar))] do
    let some (_, scope) := packages.find? (fun (name, _) => name == package)
      | errorAt {} .invalidCore "missing enumeration package"
    for literal in literals do
      let (_, env) ← names.declare scope literal .enumerationLiteral {} (.resolved {result := some type})
      names := env
  let some (_, standardScope) := packages.find? (fun (name, _) => name == "std.standard")
    | errorAt {} .invalidCore "missing STANDARD package"
  for unit in ["fs", "ps", "ns", "us", "ms", "sec", "min", "hr"] do
    let (_, env) ← names.declare standardScope (.identifier (.basic unit)) .physicalUnit
    names := env
  for code in [:256] do
    let (_, env) ← names.declare standardScope (.characterLiteral (Char.ofNat code)) .enumerationLiteral {}
      (.resolved {result := some ⟨6⟩})
    names := env
  for literal in ["note", "warning", "error", "failure"] do
    let (_, env) ← names.declare standardScope (.identifier (.basic literal)) .enumerationLiteral {}
      (.resolved {result := some ⟨10⟩})
    names := env
  return {index with names, externalPackages := external}

end LeanVHDL.ResolvedCore
