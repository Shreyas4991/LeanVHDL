/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Model

/-!
# Predefined operations on typed VHDL values

The semantic analyzer uses this module to classify types, check primitive signatures and
evaluate operations on numeric, enumeration and array values. `evalOperation` handles pure
operations whose results follow from their arguments.

`environmentProcedure` identifies the built-in `STD.ENV` termination procedures by their
declaring scope.
-/

namespace LeanVHDL.ResolvedCore.Semantic

/-- Numeric category; nominal identity is still checked separately. -/
def numeric (library : Library) (id : TypeId) : Bool :=
  match (library.types[id.index]?).map NominalType.shape with
  | some .integer | some .real | some .universalInteger | some .universalReal => true
  | _ => false

def integral (library : Library) (id : TypeId) : Bool :=
  match (library.types[id.index]?).map NominalType.shape with
  | some .integer | some .universalInteger => true | _ => false

def discrete (library : Library) (id : TypeId) : Bool :=
  integral library id || match (library.types[id.index]?).map NominalType.shape with
    | some (.enumeration _) => true | _ => false

def scalar (library : Library) (id : TypeId) : Bool :=
  numeric library id || discrete library id || match (library.types[id.index]?).map NominalType.shape with
    | some (.physical _) => true | _ => false

/-- A signal-valued attribute has its own events and can appear in a
sensitivity list independently of the signal in its prefix. -/
def implicitSignalName : String → Bool
  | "stable" | "quiet" | "transaction" | "delayed" => true
  | _ => false

/-- Identify a reference to a predefined implicit signal. -/
def isImplicitSignal (expr : Expr) : Bool :=
  match expr.term with
  | .attribute_ (.value _) name _ => implicitSignalName name
  | _ => false

/-- Signal attributes accepting an optional static TIME argument. -/
def timedSignalAttribute (name : String) : Bool :=
  ["stable", "quiet", "delayed"].contains name

/-- Select the result type from the signal prefix's nominal type. -/
def signalAttributeResult? : String → Option (TypeId → TypeId)
  | "event" | "active" | "stable" | "quiet" => some fun _ => Builtin.boolean
  | "last_event" | "last_active" => some fun _ => Builtin.time
  | "transaction" => some fun _ => Builtin.bit
  | "last_value" | "driving_value" | "delayed" => some id
  | _ => none

/-- Result type of a predefined signal attribute, including the base
type of a delayed vector. -/
def signalAttributeType? (signal : TypeId) (name : String) : Option TypeId :=
  (signalAttributeResult? name).map (· signal)

def rank? : Value → Option Int
  | .number n => if n.den == 1 then some n.num else none
  | .enumeration n => some n | _ => none

def boolValue (value : Bool) : Value := .enumeration (if value then 1 else 0)

private def evalNumeric (operator : String) (values : List Value) : Option Value :=
  match operator, values with
  | "+", [.number a] => some (.number a)
  | "-", [.number a] => some (.number (-a))
  | "abs", [.number a] => some (.number (if a < 0 then -a else a))
  | "+", [.number a, .number b] => some (.number (a+b))
  | "-", [.number a, .number b] => some (.number (a-b))
  | "*", [.number a, .number b] => some (.number (a*b))
  | "/", [.number a, .number b] => if b == 0 then none else some (.number (a/b))
  | "mod", [.number a, .number b] =>
    if a.den != 1 || b.den != 1 || b == 0 then none
    else some (.number (Rat.ofInt (a.num - b.num * (a/b).floor)))
  | "rem", [.number a, .number b] =>
    if a.den != 1 || b.den != 1 || b == 0 then none
    else some (.number (Rat.ofInt (a.num.tmod b.num)))
  | "**", [.number a, .number b] =>
    if b.den != 1 || b.num.natAbs > 10000 then none
    else if b.num < 0 then if a == 0 then none else some (.number (1 / a^b.num.natAbs))
    else some (.number (a^b.num.toNat))
  | "<", [.number a, .number b] => some (boolValue (a < b))
  | "<=", [.number a, .number b] => some (boolValue (a ≤ b))
  | ">", [.number a, .number b] => some (boolValue (a > b))
  | ">=", [.number a, .number b] => some (boolValue (a ≥ b))
  | _, _ => none

private def evalLogic (type : TypeId) (operator : String) (values : List Value) : Option Value := do
  let bits ← values.mapM fun | .enumeration p => some p | _ => none
  if type == Builtin.logic then
    let bits ← bits.mapM (fun p => Logic.all[p]?)
    let result ← match operator, bits with
      | "not", [a] => some a.not
      | "and", [a,b] => some (a.and b) | "nand", [a,b] => some (a.and b).not
      | "or", [a,b] => some (a.or b) | "nor", [a,b] => some (a.or b).not
      | "xor", [a,b] => some (a.xor b) | "xnor", [a,b] => some (a.xor b).not
      | _ , _ => none
    return .enumeration ((Logic.all.zipIdx.find? (fun (l, _) => l == result)).getD (.x, 1)).2
  else if type == Builtin.bit || type == Builtin.boolean then
    match operator, bits with
    | "not", [a] => return boolValue (a == 0)
    | "and", [a,b] => return boolValue (a == 1 && b == 1)
    | "nand", [a,b] => return boolValue (!(a == 1 && b == 1))
    | "or", [a,b] => return boolValue (a == 1 || b == 1)
    | "nor", [a,b] => return boolValue (!(a == 1 || b == 1))
    | "xor", [a,b] => return boolValue (a != b)
    | "xnor", [a,b] => return boolValue (a == b)
    | _, _ => none
  else none

/-- Pure predefined operations; history-dependent operations intentionally have no static value. -/
def evalOperation (library : Library) (operator : String) (domain result : TypeId)
    (values : List Value) : Option Value := do
  if operator == "=" || operator == "/=" then
    let [a,b] := values | none
    return boolValue (if operator == "=" then a == b else a != b)
  if operator == "resolved" then
    let [.array values] := values | none
    let logic ← values.mapM fun | .enumeration p => Logic.all[p]? | _ => none
    let resolved := Logic.resolve logic
    return .enumeration (Logic.all.zipIdx.find? (fun (l,_) => l == resolved) |>.getD (.x,1)).2
  if let some (.array _ element) := (library.types[domain.index]?).map NominalType.shape then
    if ["not", "and", "or", "nand", "nor", "xor", "xnor"].contains operator then
      let elementType ← (library.subtypes[element.index]?).map Subtype.base
      match values with
      | [.array a] => return .array (← a.mapM (fun v => evalLogic elementType operator [v]))
      | [.array a, .array b] =>
        if a.length != b.length then none
        else return .array (← (a.zip b).mapM (fun (a,b) => evalLogic elementType operator [a,b]))
      | _ => none
  if let some value := evalLogic domain operator values then return value
  if let some (.number n) := evalNumeric operator values then
    return .number (if integral library result && operator == "/" then Rat.ofInt (n.num.tdiv n.den) else n)
  if let some value := evalNumeric operator values then return value
  match operator, values with
  | "<", [.enumeration a, .enumeration b] => return boolValue (a < b)
  | "<=", [.enumeration a, .enumeration b] => return boolValue (a ≤ b)
  | ">", [.enumeration a, .enumeration b] => return boolValue (a > b)
  | ">=", [.enumeration a, .enumeration b] => return boolValue (a ≥ b)
  | "&", [.array a, .array b] => return .array (a ++ b)
  | "&", [.array a, b] => return .array (a ++ [b])
  | "&", [a, .array b] => return .array (a :: b)
  | "&", [a,b] => return .array [a,b]
  | _, _ => none

/-- The two execution-control procedures supplied by STD.ENV. -/
inductive EnvironmentProcedure where
  /-- Request a simulator stop, optionally carrying an integer status. -/
  | stop
  /-- Request completion of the simulation, optionally carrying an integer status. -/
  | finish
  deriving Repr, BEq

/-- Identify the built-in declaration by its package and library scope.
Procedures declared in a user library keep their ordinary VHDL bodies. -/
def environmentProcedure? (library : Library) (id : DeclId) : Option EnvironmentProcedure := do
  let d ← library.names.declarations[id.index]?
  guard (d.kind == .procedure)
  let action ← match d.name.key with
    | "id:finish" => some EnvironmentProcedure.finish
    | "id:stop" => some EnvironmentProcedure.stop
    | _ => none
  guard <| library.index.externalPackages.any fun pkg =>
    (library.names.declarations[pkg.index]?).any fun p =>
      p.name.key == "id:env" && p.memberScope == some d.scope &&
        library.index.libraries.any (fun l => l.name.key == "std" && l.scope == p.scope)
  return action

/-- Whether this call has a built-in effect and needs no VHDL procedure body. -/
def environmentProcedure (library : Library) (id : DeclId) : Bool :=
  (environmentProcedure? library id).isSome

/-- Recognize a member of a particular package in STD. Local names and
members of packages in other libraries cannot invoke simulator services. -/
def stdMember (library : Library) (id : DeclId) (packageName name : String) : Bool := Id.run do
  let some decl := library.names.declarations[id.index]? | return false
  if decl.name.key != "id:" ++ name then return false
  return library.index.units.any fun pkg =>
    pkg.kind == .package_ && pkg.scope == decl.scope &&
    library.index.libraries.any (fun lib => lib.declaration == pkg.library && lib.name.key == "std") &&
    library.names.declarations[pkg.declaration.index]?.any (·.name.key == "id:" ++ packageName)

/-- Only the predefined zero-argument function observes simulation time. -/
def isNow (library : Library) (id : DeclId) : Bool :=
  stdMember library id "standard" "now"

/-- Return the designator only for a member of the embedded TEXTIO interface.
The scope and source checks exclude homonyms and user-defined package bodies. -/
def textIOName? (library : Library) (id : DeclId) : Option String := do
  let decl ← library.names.declarations[id.index]?
  let .identifier (.basic name) := decl.name | none
  let pkg ← library.index.units.find? (fun u => u.scope == decl.scope && u.kind == .package_)
  let file ← library.index.sources[pkg.origin.source]?
  guard (file.library.toLower == "std" && file.tree == Standard.STD.textIO)
  return name.toLower

/-- Native procedures have neither signal drivers nor wait statements.
Their runtime implementation still checks supported services and arguments. -/
def nativeProcedure (library : Library) (id : DeclId) : Bool :=
  environmentProcedure library id ||
    (library.names.declarations[id.index]?.any (·.kind == .procedure) &&
      (textIOName? library id).isSome)

def primitiveSignature (library : Library) (op : String) (args : List TypeId) (result : TypeId) : Bool :=
  let same := args.all (· == result)
  let numericResult := numeric library result
  let physical (id : TypeId) := match (library.types[id.index]?).map NominalType.shape with | some (.physical _) => true | _ => false
  if ["=", "/=", "<", "<=", ">", ">="].contains op then
    match args with
    | [a,b] => result == Builtin.boolean && a == b
    | _ => false
  else if ["+", "-", "abs"].contains op then
    (numericResult || physical result) && same && (args.length == 1 || (op != "abs" && args.length == 2))
  else if ["mod", "rem"].contains op then integral library result && same && args.length == 2
  else if op == "**" then
    match args with | [a,b] => a == result && numericResult && integral library b | _ => false
  else if ["*", "/"].contains op then
    match args with
    | [a,b] => (numericResult && same) ||
      (physical result && ((a == result && numeric library b) || (op == "*" && b == result && numeric library a))) ||
      (op == "/" && result == Builtin.universalInteger && a == b && physical a)
    | _ => false
  else if ["not", "and", "or", "nand", "nor", "xor", "xnor"].contains op then
    let logical := [Builtin.boolean, Builtin.bit, Builtin.logic].contains result ||
      match (library.types[result.index]?).map NominalType.shape with
      | some (.array [_] element) => (library.subtypes[element.index]?).any (fun s => [Builtin.boolean, Builtin.bit, Builtin.logic].contains s.base)
      | _ => false
    logical && same && args.length == (if op == "not" then 1 else 2)
  else if op == "&" then
    match (library.types[result.index]?).map NominalType.shape with
    | some (.array [_] element) => (library.subtypes[element.index]?).any (fun s => args.length == 2 && args.all (fun a => a == result || a == s.base))
    | _ => false
  else if ["rising_edge", "falling_edge"].contains op then
    [[Builtin.bit], [Builtin.boolean], [Builtin.logic]].contains args && result == Builtin.boolean
  else if op == "resolved" then args == [Builtin.logicVector] && result == Builtin.logic
  else false

end LeanVHDL.ResolvedCore.Semantic
