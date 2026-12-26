/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.Standard.NumericStd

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

/-- Element literals of a one-dimensional array with the implicit
TO_STRING operation (§5.3.2). Mixed enumerations are ineligible. -/
def characterArray? (library : Library) (type : TypeId) : Option (List Names.Designator) := do
  let .array [_] element := (← library.types[type.index]?).shape | none
  let base := (← library.subtypes[element.index]?).base
  let .enumeration entries := (← library.types[base.index]?).shape | none
  guard (entries.all (· matches .characterLiteral _))
  return entries

/-- A signal-valued attribute has its own events and can appear in a
sensitivity list independently of the signal in its prefix. -/
def implicitSignalName : String → Bool
  | "stable" | "quiet" | "transaction" | "delayed" => true
  | _ => false

/-- A static selection of an implicit signal is itself a signal name.
For example, the low bit of a delayed vector can wake a process without
events on the other bits. A dynamic index must instead be evaluated at
run time and contributes its own dependencies to implicit sensitivity. -/
def isImplicitSignal : Expr → Bool
  | {term := .attribute_ (.value _) name _, ..} => implicitSignalName name
  | {term := .field base _, ..} | {term := .checkSubtype _ base, ..} => isImplicitSignal base
  | {term := .index base indices, ..} =>
    indices.all (·.staticness != .dynamic) && isImplicitSignal base
  | {term := .slice base range, ..} =>
    range.left.staticness != .dynamic && range.right.staticness != .dynamic && isImplicitSignal base
  | _ => false

/-- Signal attributes accepting an optional static TIME argument. -/
def timedSignalAttribute (name : String) : Bool :=
  ["stable", "quiet", "delayed"].contains name

/-- Select the result type from the signal prefix's nominal type. -/
def signalAttributeResult? : String → Option (TypeId → TypeId)
  | "event" | "active" | "driving" | "stable" | "quiet" => some fun _ => Builtin.boolean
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
  if type == Builtin.bit || type == Builtin.boolean then
    match operator, bits with
    | "??", [a] => if type == Builtin.bit then return boolValue (a == 1) else none
    | "not", [a] => return boolValue (a == 0)
    | "and", [a,b] => return boolValue (a == 1 && b == 1)
    | "nand", [a,b] => return boolValue (!(a == 1 && b == 1))
    | "or", [a,b] => return boolValue (a == 1 || b == 1)
    | "nor", [a,b] => return boolValue (!(a == 1 || b == 1))
    | "xor", [a,b] => return boolValue (a != b)
    | "xnor", [a,b] => return boolValue (a == b)
    | _, _ => none
  else none

/-- Use the selected overload's types before evaluating its values. Both
`2` and `2.0` are represented by the same rational, yet TIME division by
an integer truncates and division by a real rounds to the nearest tick. -/
def operationDomain (args : List Expr) (result : TypeId) : TypeId :=
  let types := args.map (·.type)
  if types.contains Builtin.real then Builtin.real else Numeric.domain types result

/-- Conversion to an integer rounds to nearest, breaking ties away from zero.
This rule also applies to the real scaling of physical values (§9.2.7). -/
def nearestInteger (n : Rat) : Int :=
  if n ≥ 0 then (n + 1/2).floor else (n - 1/2).ceil

/-- Numeric casts preserve exact rational values until an integer target
requires rounding. Closely related arrays retain positional element order. -/
def convertValue (library : Library) (target : TypeId) (value : Value) : Value :=
  match value with
  | .number n => if integral library target then .number (Rat.ofInt (nearestInteger n)) else value
  | _ => value

/-- Compare one-dimensional arrays of discrete elements (§9.2.3). The
first unequal position decides. A proper prefix precedes the longer value,
including when the left array is null. Both lists are in VHDL index order. -/
private def arrayOrder : List Value → List Value → Option Ordering
  | [], [] => some .eq
  | [], _ => some .lt
  | _, [] => some .gt
  | a :: xs, b :: ys => do
    if a == b then arrayOrder xs ys
    else match a, b with
      | .enumeration i, .enumeration j => some (compare i j)
      | .number i, .number j => some (if i < j then .lt else .gt)
      | _, _ => none

/-- The selected operand supplies both the value and, for an unconstrained
array, the bounds. On equality MINIMUM selects R and MAXIMUM selects L. -/
def extremumLeft? (op : String) (a b : Value) : Option Bool := do
  let order ← match a, b with
    | .array xs, .array ys => arrayOrder xs ys
    | _, _ => arrayOrder [a] [b]
  return if op == "minimum" then order == .lt else order != .lt

/-- Identify the two implicit extrema after overload resolution. -/
def isExtremum (op : String) : Bool :=
  op == "minimum" || op == "maximum"

/-- The identity of a null array reduction is an attribute of the declared
element subtype. Keep the subtype ID so generic bounds can be evaluated
in the current instance rather than at analysis time. -/
def extremumIdentity? (library : Library) (op : String) (domain : TypeId) :
    Option (SubtypeId × String) := do
  let .array [_] element := (← library.types[domain.index]?).shape | none
  return (element, if op == "minimum" then "high" else "low")

/-- A nonempty array of scalar elements reduces in positional order.
A left fold is equivalent to the recursive definition for scalar values. -/
def reduceExtremum (op : String) (xs : List Value) : Option Value := do
  let x :: rest := xs | none
  rest.foldlM (fun a b => do return if ← extremumLeft? op a b then a else b) x

/-- The selected parameter types distinguish array elements from arrays.
An element may itself be an array, so inspecting its value alone is insufficient. -/
def concatenate (result : TypeId) (args : List Expr) (values : List Value) : Option Value := do
  let [a,b] := args | none
  let [x,y] := values | none
  let elements := fun (e : Expr) (v : Value) => do
    if e.type != result then return [v]
    let .array xs := v | none
    return xs
  return .array ((← elements a x) ++ (← elements b y))

/-- The six predefined shifts and rotations share a vector and INTEGER profile. -/
def isPredefinedShift (op : String) : Bool :=
  ["sll", "srl", "sla", "sra", "rol", "ror"].contains op

/-- Matching operators have a scalar logic result, unlike ordinary comparisons. -/
def isMatchingRelation (op : String) : Bool :=
  ["?=", "?/=", "?<", "?<=", "?>", "?>="].contains op

/-- BIT and BOOLEAN reductions complement the final result once for
NAND, NOR and XNOR. Null arrays return the corresponding identity. -/
private def reduction (op : String) (xs : List Value) : Value :=
  let one := boolValue true
  let state := match op with
    | "and" | "nand" => xs.all (· == one)
    | "or" | "nor" => xs.any (· == one)
    | _ => xs.foldl (fun b x => b != (x == one)) false
  boolValue (state != ["nand", "nor", "xnor"].contains op)

/-- Pure predefined operations; history-dependent operations intentionally have no static value. -/
def evalOperation (library : Library) (operator : String) (domain result : TypeId)
    (values : List Value) : Option Value := do
  -- The scheduler stores integral femtoseconds independently of the display unit.
  if operator == "resolution_limit" && result == Builtin.time && values.isEmpty then
    return .number (TimeUnit.scaleFs .fs)
  if domain == Builtin.boolean && operator == "to_string" then
    let [.enumeration n] := values | none
    let text := if n == 0 then "false" else "true"
    return .array (text.toList.map fun c => .enumeration c.toNat)
  if [Builtin.bit, Builtin.bitVector].contains domain && result == Builtin.string then
    let name := match operator with
      | "to_hex_string" => "to_hstring"
      | "to_octal_string" => "to_ostring"
      | "to_binary_string" | "to_bstring" => "to_string"
      | _ => operator
    return ← IEEE.evaluate name domain result values
  if isExtremum operator then
    if let [.array xs] := values then return ← reduceExtremum operator xs
  if Numeric.handles operator domain result then
    let outcome ← (Numeric.evaluate operator domain result values).toOption
    guard (outcome.kind == .warning)
    return outcome.value
  if isMatchingRelation operator then
    let (value, issue) ← IEEE.matching operator result values
    guard issue.isNone
    return value
  if isExtremum operator then
    let [a,b] := values | none
    return if ← extremumLeft? operator a b then a else b
  if isPredefinedShift operator && domain != Builtin.logicVector then
    let [.array xs, .number n] := values | none
    guard (n.den == 1)
    return .array (IEEE.shift operator xs n.num (boolValue false))
  if operator == "=" || operator == "/=" then
    let [a,b] := values | none
    return boolValue (if operator == "=" then a == b else a != b)
  if !["<", "<=", ">", ">=", "&"].contains operator &&
      ([Builtin.logic, Builtin.logicVector].contains domain ||
       [Builtin.logic, Builtin.logicVector].contains result) then
    return ← IEEE.evaluate operator domain result values
  if let some (.array _ element) := (library.types[domain.index]?).map NominalType.shape then
    if ["<", "<=", ">", ">="].contains operator then
      let [.array xs, .array ys] := values | none
      let order ← arrayOrder xs ys
      return boolValue (match operator with
        | "<" => order == .lt
        | "<=" => order != .gt
        | ">" => order == .gt
        | _ => order != .lt)
    if ["not", "and", "or", "nand", "nor", "xor", "xnor"].contains operator then
      let elementType ← (library.subtypes[element.index]?).map Subtype.base
      match values with
      | [.array a] =>
        if operator != "not" then return reduction operator a
        return .array (← a.mapM (fun v => evalLogic elementType operator [v]))
      | [.array a, .array b] =>
        if a.length != b.length then none
        else return .array (← (a.zip b).mapM (fun (a,b) => evalLogic elementType operator [a,b]))
      | _ => none
  if let some value := evalLogic domain operator values then return value
  if let some value := evalNumeric operator values then
    let .number n := value | return value
    if let some (.physical _) := (library.types[result.index]?).map NominalType.shape then
      if domain == Builtin.real then return .number (Rat.ofInt (nearestInteger n))
      return .number (Rat.ofInt (n.num.tdiv n.den))
    if integral library result && operator == "/" then return .number (Rat.ofInt (n.num.tdiv n.den))
    return value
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

/-- Return the designator for STD.TEXTIO and IEEE logic I/O procedures.
The scope and source checks exclude homonyms and user-defined package bodies. -/
def textIOName? (library : Library) (id : DeclId) : Option String := do
  let decl ← library.names.declarations[id.index]?
  let .identifier (.basic name) := decl.name | none
  if decl.kind == .procedure && (library.logicScope == some decl.scope ||
      library.numericScope == some decl.scope ||
      library.numericBitScope == some decl.scope) then
    return name.toLower
  let pkg ← library.index.units.find? (fun u => u.scope == decl.scope && u.kind == .package_)
  let file ← library.index.sources[pkg.origin.source]?
  guard (file.library.toLower == "std" && file.tree == Standard.STD.textIO)
  return name.toLower

/-- Native procedures have neither signal drivers nor wait statements.
Their runtime implementation still checks supported services and arguments. -/
def nativeProcedure (library : Library) (id : DeclId) : Bool :=
  environmentProcedure library id ||
    library.index.implicitOperators.any (fun op => op.declaration == id &&
      [.fileProcedure, .endfile, .deallocate].contains op.layout) ||
    library.names.declarations[id.index]?.any (fun d =>
      d.kind == .procedure && (library.fixedScopes.contains d.scope || library.floatScopes.contains d.scope)) ||
    (library.names.declarations[id.index]?.any (·.kind == .procedure) &&
      (textIOName? library id).isSome)

def primitiveSignature (library : Library) (op : String) (args : List TypeId) (result : TypeId) : Bool := Id.run do
  if op == "resolution_limit" then return args.isEmpty && result == Builtin.time
  if op == "??" && args == [Builtin.bit] && result == Builtin.boolean then return true
  if result == Builtin.string then
    if op == "to_string" then
      if let [type] := args then
        if scalar library type || (characterArray? library type).isSome then return true
      if [[Builtin.real, Builtin.integer], [Builtin.real, Builtin.string],
          [Builtin.time, Builtin.time]].contains args then return true
    if args == [Builtin.bitVector] && ["to_string", "to_hstring", "to_ostring",
        "to_bstring", "to_binary_string", "to_hex_string", "to_octal_string"].contains op then
      return true
  if Numeric.signature op args result || IEEE.signature op args result then return true
  let element := fun (type : TypeId) => do
    let .array [_] sid := (← library.types[type.index]?).shape | none
    return (← library.subtypes[sid.index]?).base
  if let [a,b] := args then
    if isExtremum op then
      return a == b && b == result && (scalar library a || (element a).any (discrete library))
    if isMatchingRelation op then
      return a == b && [Builtin.logic, Builtin.bit].contains result &&
        (a == result || (["?=", "?/="].contains op && element a == some result))
    if isPredefinedShift op then
      return a == result && b == Builtin.integer && (element a).any ([Builtin.bit, Builtin.boolean].contains ·)
  if let [a] := args then
    if isExtremum op then return element a == some result && scalar library result
    if ["and", "nand", "or", "nor", "xor", "xnor"].contains op then
      return [Builtin.bit, Builtin.boolean].contains result && element a == some result
  let same := args.all (· == result)
  let numericResult := numeric library result
  let physical (id : TypeId) := match (library.types[id.index]?).map NominalType.shape with | some (.physical _) => true | _ => false
  return if ["=", "/=", "<", "<=", ">", ">="].contains op then
    match args with
    | [a,b] => result == Builtin.boolean && a == b
    | _ => false
  else if ["+", "-", "abs"].contains op then
    (numericResult || physical result) && same && (args.length == 1 || (op != "abs" && args.length == 2))
  else if ["mod", "rem"].contains op then (integral library result || physical result) && same && args.length == 2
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
  else false

end LeanVHDL.ResolvedCore.Semantic
