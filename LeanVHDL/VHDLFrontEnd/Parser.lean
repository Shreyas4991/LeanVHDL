/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Lexer

/-!
# Parsing VHDL source and fragments

The parser builds concrete syntax trees for design files, expressions, declarations and
statements. Lean quotations and file input share the same grammar and source locations.

`parse` selects a grammar entry point from `Fragment` and requires it to consume the entire
input. Name resolution, type checking and elaboration take place in `ResolvedCore`.
-/

namespace LeanVHDL.VHDLFrontEnd
open CST

inductive Fragment where
  | design | expression | declaration | sequential | concurrent
  deriving Repr, BEq, Inhabited, Lean.ToExpr

private structure ParseState where
  tokens : Array Token
  position : Nat := 0
  output : Array Tree := #[]

private abbrev P := StateT ParseState (Except Diagnostic)

private def current : P Token := do
  let s ← get
  return s.tokens[s.position]!

private def isAt (text : String) : P Bool := return (← current).canonical == text

private def look (n : Nat) : P String := do
  let s ← get
  return (s.tokens[s.position + n]?).map Token.canonical |>.getD ""

private def fail (message : String) : P α := do
  let t ← current
  throw ({ offset := t.span.start, message := message ++
    (if t.kind == .eof then " at end of source" else s!"; found '{t.text}'") } : Diagnostic)

private def take : P Unit := do
  let t ← current
  if t.kind == .eof then fail "unexpected end of source"
  modify fun s => { s with position := s.position + 1, output := s.output.push (.token t) }

private def expect (text : String) : P Unit := do
  if !(← isAt text) then fail s!"expected '{text}'"
  take

private def accept (text : String) : P Bool := do
  if ← isAt text then take; return true
  return false

private def node (kind : Kind) (body : P Unit) : P Unit := do
  let outer := (← get).output
  modify fun s => { s with output := #[] }
  body
  let cs := (← get).output.toList
  modify fun s => { s with output := outer.push (.node kind cs) }

private def wrap (start : Nat) (kind : Kind) : P Unit := do
  modify fun s => { s with output :=
    (s.output.extract 0 start).push (.node kind (s.output.extract start s.output.size).toList) }

private def identifier : P Unit := do
  let k := (← current).kind
  if k != .identifier && k != .extendedIdentifier then fail "expected identifier"
  take

private def identifiers : P Unit := node .identifierList do
  identifier
  while ← accept "," do identifier

private def optionalEndName : P Unit := do
  if (← current).kind == .identifier || (← current).kind == .extendedIdentifier then identifier

mutual

private partial def name : P Unit := node .name do
  let start := (← get).output.size
  if ← accept "<<" then
    node .externalName do
      unless ["signal", "constant", "variable"].contains (← current).canonical do
        fail "expected an external object class"
      take
      if ← accept "@" then
        identifier
        expect "."
        identifier
        expect "."
        identifier
        while ← accept "." do identifier
      else
        if !(← accept ".") then
          while ← accept "^" do expect "."
        repeat
          identifier
          if ← accept "(" then
            expression
            expect ")"
            expect "."
          else if !(← accept ".") then break
      expect ":"
      subtype
      expect ">>"
  else if (← current).kind == .string || (← current).kind == .character then take
  else identifier
  repeat
    if ← accept "." then
      if !(← accept "all") then
        if (← current).kind == .string || (← current).kind == .character then take
        else identifier
      wrap start .selectedName
    else if ← isAt "(" then
      associations
      wrap start .appliedName
    else if ← isAt "[" then
      -- A following apostrophe makes the signature part of the prefix.
      -- Otherwise leave it for the alias or entity specification.
      let saved ← get
      signature
      unless ← isAt "'" do
        set saved
        break
    else if (← isAt "'") && (← look 1) != "(" then
      take
      if (← current).kind == .keyword then take else identifier
      if ← isAt "(" then associations
      wrap start .attributeName
    else break

private partial def associations (portActual : Bool := false) : P Unit := node .associationList do
  expect "("
  if ← isAt ")" then fail "an association list must not be empty"
  association portActual
  while ← accept "," do association portActual
  expect ")"

private partial def association (portActual : Bool := false) : P Unit := node .association do
  if portActual then discard (accept "inertial")
  discreteOrChoice
  while ← accept "|" do discreteOrChoice
  if ← accept "=>" then
    if !(← accept "open") then
      if portActual then discard (accept "inertial")
      expression

private partial def discreteOrChoice : P Unit := do
  if (← isAt "others") || (← isAt "open") then node .choice take
  else
    let start := (← get).output.size
    expression
    if (← isAt "to") || (← isAt "downto") then
      take
      expression
      wrap start .range
    else if ← accept "range" then
      if !(← accept "<>") then discreteOrChoice
      wrap start .range

private partial def expression : P Unit := node .expression do
  if ← isAt "??" then node .unaryExpr do take; primary
  else logicalExpression

private partial def logicalExpression : P Unit := do
  let start := (← get).output.size
  relation
  let op := (← current).canonical
  if ["and", "or", "xor", "xnor", "nand", "nor"].contains op then
    take; relation; wrap start .binaryExpr
    if op != "nand" && op != "nor" then
      while ← isAt op do take; relation; wrap start .binaryExpr

private partial def relation : P Unit := do
  let start := (← get).output.size
  shiftExpression
  if ["=", "/=", "<", "<=", ">", ">=", "?=", "?/=", "?<", "?<=", "?>", "?>="].contains (← current).canonical then
    take; shiftExpression; wrap start .binaryExpr

private partial def shiftExpression : P Unit := do
  let start := (← get).output.size
  simpleExpression
  if ["sll", "srl", "sla", "sra", "rol", "ror"].contains (← current).canonical then
    take; simpleExpression; wrap start .binaryExpr

private partial def simpleExpression : P Unit := do
  let start := (← get).output.size
  if (← isAt "+") || (← isAt "-") then
    take; term; wrap start .unaryExpr
  else term
  while ["+", "-", "&"].contains (← current).canonical do
    take; term; wrap start .binaryExpr

private partial def term : P Unit := do
  let start := (← get).output.size
  factor
  while ["*", "/", "mod", "rem"].contains (← current).canonical do
    take; factor; wrap start .binaryExpr

/-- VHDL-2008 reduction operators occupy the same unary position as `not`. -/
private partial def factor : P Unit := do
  let start := (← get).output.size
  if ["not", "abs", "and", "nand", "or", "nor", "xor", "xnor"].contains (← current).canonical then
    take; primary; wrap start .unaryExpr
  else
    primary
    if ← accept "**" then primary; wrap start .binaryExpr

/-- Keep the type mark and operand together inside a qualified allocator. -/
private partial def nameOrQualification : P Unit := do
  let start := (← get).output.size
  name
  if ← accept "'" then
    if !(← isAt "(") then fail "expected qualified expression"
    primary
    wrap start .qualifiedExpr

/-- Parse a primary, distinguishing aggregates from parenthesized expressions. -/
private partial def primary : P Unit := do
  let t ← current
  if ← accept "new" then node .allocator nameOrQualification
  else if ← isAt "(" then
    let start := (← get).output.size
    expect "("
    association
    let mut aggregate := (← get).output.back!.children.any fun
      | .token t => t.text == "=>"
      | _ => false
    while ← accept "," do
      aggregate := true
      association
    expect ")"
    wrap start (if aggregate then .aggregate else .parenthesizedExpr)
  else if t.kind == .numeric then
    let start := (← get).output.size
    node .literal take
    if (← current).kind == .identifier then
      identifier
      wrap start .physicalLiteral
  else if t.kind == .string && ["(", ".", "[", "'"].contains (← look 1) then
    -- A quoted operator can also name its own declarative region (§8.3).
    name
  else if t.kind == .character || t.kind == .string || t.kind == .bitString || t.canonical == "null" then
    node .literal take
  else nameOrQualification

/-- Parentheses distinguish array element resolution from whole-object resolution. -/
private partial def elementResolution : P Unit := node .elementResolution do
  expect "("
  if ← isAt "(" then elementResolution
  else if [".", ")"].contains (← look 1) then name
  else
    repeat
      node .association do
        identifier
        if ← isAt "(" then elementResolution else name
      unless ← accept "," do break
  expect ")"

/-- Parse a subtype mark with optional resolution and range constraint. -/
private partial def subtype : P Unit := node .subtypeIndication do
  let element ← isAt "("
  if element then elementResolution
  name
  -- A leading resolution function followed by the type mark.
  if !element && ((← current).kind == .identifier || (← current).kind == .extendedIdentifier) then name
  if ← accept "range" then discreteOrChoice

/-- Parse the generic or port header and its terminating semicolon. -/
private partial def interfaceClause (isGeneric : Bool) : P Unit :=
  node (if isGeneric then .genericClause else .portClause) do
    expect (if isGeneric then "generic" else "port")
    interfaceList isGeneric
    expect ";"

/-- A generic list may also introduce a formal package. -/
private partial def interfaceList (isGeneric : Bool := false) : P Unit := node .parameterList do
  expect "("
  interface isGeneric
  while ← accept ";" do
    if ← isAt ")" then fail "trailing ';' is not permitted in an interface list"
    interface isGeneric
  expect ")"

/-- The box and default forms are specific to interface package generic maps. -/
private partial def interfacePackage : P Unit := node .interfacePackage do
  expect "package"
  identifier
  expect "is"
  expect "new"
  name
  node .genericMap do
    expect "generic"
    expect "map"
    if (← isAt "(") && ["<>", "default"].contains (← look 1) then
      take
      take
      expect ")"
    else associations

/-- The subprogram specification in a generic list has no trailing
semicolon. Its default is either a selected name or a box (§6.5.4). -/
private partial def interfaceSubprogram : P Unit := node .interfaceSubprogram do
  let purity := (← isAt "pure") || (← isAt "impure")
  if purity then take
  let function ← accept "function"
  if !function then
    if purity then fail "purity applies only to functions"
    expect "procedure"
  if function && (← current).kind == .string then take else identifier
  if ← accept "parameter" then interfaceList
  else if ← isAt "(" then interfaceList
  if function then expect "return"; name
  if ← accept "is" then
    if !(← accept "<>") then name

/-- Parse one interface declaration, retaining its object class and mode. -/
private partial def interface (isGeneric : Bool) : P Unit := node .interfaceDecl do
  if isGeneric && (← isAt "type") then
    node .interfaceType do take; identifier
    return
  if isGeneric && ["pure", "impure", "function", "procedure"].contains (← current).canonical then
    interfaceSubprogram
    return
  if isGeneric && (← isAt "package") then
    interfacePackage
    return
  if ["signal", "constant", "variable", "file"].contains (← current).canonical then take
  identifiers
  expect ":"
  if ["in", "out", "inout", "buffer", "linkage"].contains (← current).canonical then take
  subtype
  discard (accept "bus")
  if ← accept ":=" then expression

private partial def mapClause (generic : Bool) : P Unit := node (if generic then .genericMap else .portMap) do
  expect (if generic then "generic" else "port")
  expect "map"
  associations (!generic)

/-- A disconnection specification belongs to a declarative part that can
declare signals. Process, subprogram and package bodies exclude it. -/
private partial def declarations (allowDisconnect : Bool) : P Unit := do
  while !(← isAt "begin") && !(← isAt "end") do
    if !allowDisconnect && (← isAt "disconnect") then
      fail "disconnection specification is not permitted in this declarative part"
    declaration

/-- Parse the parameter and result marks that disambiguate an overloaded alias. -/
private partial def signature : P Unit := node .signature do
  expect "["
  if !(← isAt "return") && !(← isAt "]") then
    name
    while ← accept "," do name
  if ← accept "return" then name
  expect "]"

/-- Read the optional generic and port clauses of a component. -/
private partial def componentDeclaration : P Unit := node .componentDecl do
  take
  identifier
  discard (accept "is")
  if ← isAt "generic" then interfaceClause true
  if ← isAt "port" then interfaceClause false
  expect "end"
  expect "component"
  optionalEndName
  expect ";"

/-- Read an explicit signal list or wildcard, followed by its type mark and delay. -/
private partial def disconnectionSpecification : P Unit := node .disconnectionSpec do
  take
  if (← isAt "all") || (← isAt "others") then take
  else
    name
    while ← accept "," do name
  expect ":"
  name
  expect "after"
  expression
  expect ";"

/-- Parse an attribute declaration or a specification with a list of entity designators. -/
private partial def attributeDeclaration : P Unit := node .attributeDecl do
  take
  identifier
  if ← accept ":" then name
  else
    expect "of"
    if (← isAt "all") || (← isAt "others") then take
    else
      repeat
        name
        if ← isAt "[" then signature
        if !(← accept ",") then break
    expect ":"
    take
    expect "is"
    expression
  expect ";"

/-- A template specifies entity classes. Only the last class can
repeat. A declaration gives the constituents of a named instance. -/
private partial def groupDeclaration : P Unit := do
  let template ← look 2
  node (if template == "is" then .groupTemplate else .groupDecl) do
    expect "group"
    identifier
    if ← accept "is" then
      expect "("
      repeat
        unless ["entity", "architecture", "configuration", "procedure", "function",
            "package", "type", "subtype", "constant", "signal", "variable", "component",
            "label", "literal", "units", "group", "file"].contains (← current).canonical do
          fail "expected an entity class"
        take
        if ← accept "<>" then break
        unless ← accept "," do break
    else
      expect ":"
      node .name do
        identifier
        while ← accept "." do identifier
      expect "("
      repeat
        if (← current).kind == .character then node .name take else name
        unless ← accept "," do break
    expect ")"
    expect ";"

/-- Dispatch a declarative item using its leading keyword. -/
private partial def declaration : P Unit := do
  match (← current).canonical with
  | "signal" => objectDeclaration .signalDecl
  | "constant" => objectDeclaration .constantDecl
  | "variable" | "shared" => objectDeclaration .variableDecl
  | "file" => objectDeclaration .fileDecl
  | "component" => componentDeclaration
  | "group" => groupDeclaration
  | "subtype" => node .subtypeDecl do
    take
    identifier
    expect "is"
    subtype
    expect ";"
  | "type" => typeDeclaration
  | "function" | "procedure" | "pure" | "impure" => subprogram
  | "package" => packageUnit
  | "use" => contextItem
  | "for" => configurationSpecification
  | "disconnect" => disconnectionSpecification
  | "alias" => node .aliasDecl do
    take
    if (← current).kind == .string || (← current).kind == .character then take else identifier
    if ← accept ":" then subtype
    expect "is"
    name
    if ← isAt "[" then signature
    expect ";"
  | "attribute" => attributeDeclaration
  | _ => fail "expected a supported VHDL declaration"

private partial def objectDeclaration (kind : Kind) : P Unit := node kind do
  discard (accept "shared")
  take
  identifiers
  expect ":"
  subtype
  if (← isAt "bus") || (← isAt "register") then take
  if ← accept ":=" then expression
  else if ← accept "open" then
    expression
    expect "is"
    expression
  else if ← accept "is" then expression
  expect ";"

private partial def typeDeclaration : P Unit := node .typeDecl do
  expect "type"
  identifier
  if ← accept ";" then return
  expect "is"
  match (← current).canonical with
  | "(" => node .enumerationType do
    expect "("
    enumLiteral
    while ← accept "," do enumLiteral
    expect ")"
  | "array" => node .arrayType do
    take
    expect "("
    discreteOrChoice
    let unbounded := (← get).output.back!.tokens.getLast?.any (·.text == "<>")
    while ← accept "," do
      discreteOrChoice
      if unbounded != (← get).output.back!.tokens.getLast?.any (·.text == "<>") then
        fail "array indices must be either all constrained or all unconstrained"
    expect ")"
    expect "of"
    subtype
  | "record" => node .recordType do
    take
    if ← isAt "end" then fail "record type requires at least one element"
    while !(← isAt "end") do
      identifiers
      expect ":"
      subtype
      expect ";"
    expect "end"
    expect "record"
    optionalEndName
  | "access" => node .accessType do take; subtype
  | "file" => do take; expect "of"; name
  | "range" => node .rangeType do
    take
    discreteOrChoice
    if ← accept "units" then node .physicalType do
      identifier
      expect ";"
      while !(← isAt "end") do
        identifier
        expect "="
        expression
        expect ";"
      expect "end"
      expect "units"
      optionalEndName
  | "protected" => node .protectedType do
    take
    let body ← accept "body"
    if body then declarations false
    else
      while !(← isAt "end") do
        unless ["procedure", "function", "pure", "impure", "attribute", "use"].contains
            (← current).canonical do fail "expected protected type member"
        declaration
        if (← get).output.back!.kind? == some .subprogramBody then
          fail "subprogram body belongs in the protected type body"
    expect "end"
    expect "protected"
    if body then expect "body"
    optionalEndName
  | _ => fail "expected a supported type definition"
  expect ";"

private partial def enumLiteral : P Unit := do
  if (← current).kind == .character then take else identifier

/-- Parse a subprogram, checking any repeated closing designator against the opening one. -/
private partial def subprogram : P Unit := do
  let outer := (← get).output.size
  if (← isAt "pure") || (← isAt "impure") then take
  let function ← accept "function"
  if !function then expect "procedure"
  let designator ← current
  if function && designator.kind == .string then take else identifier
  if (← isAt "is") && (← look 1) == "new" then
    take
    take
    name
    if ← isAt "[" then signature
    if ← isAt "generic" then mapClause true
    expect ";"
    wrap outer .subprogramDecl
    return
  if ← isAt "generic" then
    node .genericClause do
      take
      interfaceList true
    if ← isAt "generic" then mapClause true
  if ← accept "parameter" then interfaceList
  else if ← isAt "(" then interfaceList
  if function then expect "return"; subtype
  if ← accept ";" then wrap outer .subprogramDecl; return
  expect "is"
  declarations false
  expect "begin"
  sequentialStatements
  expect "end"
  discard (accept (if function then "function" else "procedure"))
  if !(← isAt ";") then
    let closing ← current
    let matchesName := if designator.kind == .string then
        closing.kind == .string && closing.text.toLower == designator.text.toLower
      else closing.canonical == designator.canonical
    if !matchesName then fail "closing subprogram designator does not match"
    take
  expect ";"
  wrap outer .subprogramBody

private partial def contextItem : P Unit := do
  let keyword := (← current).canonical
  node (if keyword == "library" then .libraryClause else if keyword == "use" then .useClause else .contextReference) do
    take
    name
    while ← accept "," do name
    expect ";"

private partial def packageUnit : P Unit := do
  let start := (← get).output.size
  expect "package"
  let body ← accept "body"
  identifier
  expect "is"
  if ← accept "new" then
    name
    if ← isAt "generic" then mapClause true
    expect ";"
    wrap start .packageInstantiation
    return
  if !body && (← isAt "generic") then
    interfaceClause true
    if ← isAt "generic" then
      mapClause true
      expect ";"
  declarations (!body)
  expect "end"
  if ← accept "package" then
    if body then discard (accept "body")
  optionalEndName
  expect ";"
  wrap start (if body then .packageBody else .packageDecl)

private partial def bindingIndication : P Unit := node .bindingIndication do
  if ← accept "use" then
    if (← isAt "entity") || (← isAt "configuration") then take; name
    else expect "open"
  else if !(← isAt "generic") && !(← isAt "port") then fail "binding indication requires an entity aspect or a map"
  if ← isAt "generic" then mapClause true
  if ← isAt "port" then mapClause false
  expect ";"

private partial def instantiationList : P Unit := node .instantiationList do
  if (← isAt "all") || (← isAt "others") then take
  else
    name
    while ← accept "," do name

private partial def configurationSpecification : P Unit := node .configurationSpec do
  expect "for"
  instantiationList
  expect ":"
  name
  bindingIndication
  if (← isAt "end") && (← look 1) == "for" then
    take
    take
    expect ";"

/-- A configuration admits USE clauses, attribute specifications and
group declarations. Attribute declarations and group templates are excluded. -/
private partial def configurationDeclarations : P Unit := do
  repeat
    match (← current).canonical with
    | "use" => contextItem
    | "attribute" =>
      unless (← look 2) == "of" do fail "expected an attribute specification"
      attributeDeclaration
    | "group" =>
      unless (← look 2) == ":" do fail "expected a group declaration"
      groupDeclaration
    | _ => break

private partial def configurationItem : P Unit := do
  let start := (← get).output.size
  expect "for"
  instantiationList
  if ← accept ":" then
    name
    if (← isAt "use") || (← isAt "generic") || (← isAt "port") then bindingIndication
    if ← isAt "for" then configurationItem
    expect "end"
    expect "for"
    expect ";"
    wrap start .componentConfiguration
  else
    while !(← isAt "end") do
      if ← isAt "use" then contextItem else configurationItem
    expect "end"
    expect "for"
    expect ";"
    wrap start .blockConfiguration

private partial def unit : P Unit := do
  match (← current).canonical with
  | "entity" => node .entityDecl do
    take
    identifier
    expect "is"
    if ← isAt "generic" then interfaceClause true
    if ← isAt "port" then interfaceClause false
    declarations true
    if ← accept "begin" then concurrentStatements
    expect "end"
    discard (accept "entity")
    optionalEndName
    expect ";"
  | "architecture" => node .architectureBody do
    take
    identifier
    expect "of"
    name
    expect "is"
    declarations true
    expect "begin"
    concurrentStatements
    expect "end"
    discard (accept "architecture")
    optionalEndName
    expect ";"
  | "package" => packageUnit
  | "context" => node .contextDecl do
    take
    identifier
    expect "is"
    while !(← isAt "end") do contextItem
    expect "end"
    discard (accept "context")
    optionalEndName
    expect ";"
  | "configuration" => node .configurationDecl do
    take
    identifier
    expect "of"
    name
    expect "is"
    configurationDeclarations
    configurationItem
    expect "end"
    discard (accept "configuration")
    optionalEndName
    expect ";"
  | _ => fail "expected entity, architecture, package, or context declaration"

private partial def waveform : P Unit := node .waveform do
  if ← accept "unaffected" then return
  waveformElement
  while ← accept "," do waveformElement

private partial def waveformElement : P Unit := node .waveformElement do
  expression
  if ← accept "after" then expression

private partial def delayMechanism : P Unit := node .delayMechanism do
  if ← accept "reject" then expression; expect "inertial"
  else if !(← accept "transport") then discard (accept "inertial")

/-- A force mode applies to every alternative. An omitted mode depends on
the target declaration and is resolved during semantic analysis. -/
private partial def forceMode : P Unit := do
  if (← isAt "in") || (← isAt "out") then take

/-- A conditional force selects expressions. Only ordinary signal assignments
can contain delays or a comma-separated waveform. Release has no alternatives. -/
private partial def assignmentTail (concurrent : Bool) (isVariable : Bool := false) : P Unit := do
  if !concurrent && !isVariable && (← accept "release") then
    forceMode
    expect ";"
    return
  let forcing ← if concurrent || isVariable then pure false else accept "force"
  if forcing then forceMode
  if !isVariable && !forcing then
    if concurrent then discard (accept "guarded")
    delayMechanism
  repeat
    if isVariable || forcing then expression else waveform
    if !(← accept "when") then break
    expression
    if !(← accept "else") then break
  expect ";"

private partial def sequentialStatements : P Unit := node .sequentialStatements do
  while !(["end", "else", "elsif", "when"].contains (← current).canonical) do sequential

private partial def sequential : P Unit := do
  if (← look 1) == ":" then node .labelledStmt do
    identifier; expect ":"; sequential
  else match (← current).canonical with
  | "if" => conditional false
  | "case" => caseStatement false
  | "for" | "while" | "loop" => node .loopStmt do
    if ← accept "for" then identifier; expect "in"; discreteOrChoice
    else if ← accept "while" then expression
    expect "loop"
    sequentialStatements
    expect "end"
    expect "loop"
    optionalEndName
    expect ";"
  | "wait" => node .waitStmt do
    take
    if ← accept "on" then
      name
      while ← accept "," do name
    if ← accept "until" then expression
    if ← accept "for" then expression
    expect ";"
  | "assert" => assertion
  | "report" => node .reportStmt do
    take; expression
    if ← accept "severity" then expression
    expect ";"
  | "null" => node .nullStmt do take; expect ";"
  | "return" => node .returnStmt do
    take
    if !(← isAt ";") then expression
    expect ";"
  | "next" | "exit" => do
    let k := if (← isAt "next") then Kind.nextStmt else Kind.exitStmt
    node k do
      take
      optionalEndName
      if ← accept "when" then expression
      expect ";"
  | "with" => selectedAssignment false
  | _ => simpleStatement false

private partial def conditional (generate : Bool) : P Unit := node (if generate then .ifGenerate else .ifStmt) do
  expect "if"
  if generate && (← look 1) == ":" then identifier; expect ":"
  expression
  expect (if generate then "generate" else "then")
  if generate then generateBody else sequentialStatements
  while ← isAt "elsif" do node .elsifBranch do
    take
    if generate && (← look 1) == ":" then identifier; expect ":"
    expression
    expect (if generate then "generate" else "then")
    if generate then generateBody else sequentialStatements
  if ← isAt "else" then node .elseBranch do
    take
    if generate then
      if (← look 1) == ":" then identifier; expect ":"
      expect "generate"
      generateBody
    else sequentialStatements
  expect "end"
  expect (if generate then "generate" else "if")
  optionalEndName
  expect ";"

private partial def caseStatement (generate : Bool) : P Unit := node (if generate then .caseGenerate else .caseStmt) do
  expect "case"
  let matching ← accept "?"
  if matching && generate then fail "case generate does not allow a matching selector"
  expression
  expect (if generate then "generate" else "is")
  if !(← isAt "when") then fail "expected a case alternative"
  while ← isAt "when" do node .caseAlternative do
    take
    if generate && (← look 1) == ":" then identifier; expect ":"
    discreteOrChoice
    while ← accept "|" do discreteOrChoice
    expect "=>"
    if generate then generateBody else sequentialStatements
  expect "end"
  expect (if generate then "generate" else "case")
  if matching then expect "?"
  optionalEndName
  expect ";"

private partial def assertion : P Unit := node .assertionStmt do
  expect "assert"
  expression
  if ← accept "report" then expression
  if ← accept "severity" then expression
  expect ";"

/-- Keep aggregate targets distinct from calls and ordinary names.
A parenthesized expression alone is not an assignment target. -/
private partial def assignmentTarget : P Bool := do
  if !(← isAt "(") then name; return false
  primary
  unless (← get).output.back!.kind? == some .aggregate do fail "expected an aggregate target"
  return true

/-- A concurrent selected assignment may place GUARDED before its delay mechanism.
The sequential form also permits variable targets and has no guard keyword. -/
private partial def selectedAssignment (concurrent : Bool) : P Unit := node .selectedAssignment do
  expect "with"
  expression
  expect "select"
  discard (accept "?")
  discard assignmentTarget
  let isVariable ← if concurrent then pure false else accept ":="
  let mut expressions := isVariable
  if !isVariable then
    expect "<="
    if !concurrent && (← accept "force") then
      forceMode
      expressions := true
    else
      if concurrent then discard (accept "guarded")
      delayMechanism
  repeat
    if expressions then expression else waveform
    expect "when"
    discreteOrChoice
    while ← accept "|" do discreteOrChoice
    if !(← accept ",") then break
  expect ";"

private partial def simpleStatement (concurrent : Bool) : P Unit := do
  let start := (← get).output.size
  let aggregate ← assignmentTarget
  if ← accept "<=" then assignmentTail concurrent; wrap start .signalAssignment
  else if ← accept ":=" then
    if concurrent then fail "variable assignments are sequential statements"
    assignmentTail false true
    wrap start .variableAssignment
  else if aggregate then fail "expected an assignment after an aggregate target"
  else if concurrent && ((← isAt "port") || (← isAt "generic")) then
    if ← isAt "generic" then mapClause true
    if ← isAt "port" then mapClause false
    expect ";"
    wrap start .instantiation
  else expect ";"; wrap start .procedureCall

private partial def concurrentStatements : P Unit := node .concurrentStatements do
  while !(["end", "elsif", "else", "when"].contains (← current).canonical) do concurrent

private partial def flattenPostponed (start : Nat) : P Unit := do
  let last := (← get).output.back!
  modify fun state => {state with output := state.output.pop}
  for child in last.children do modify fun state => {state with output := state.output.push child}
  wrap start (last.kind?.getD .procedureCall)

private partial def concurrent : P Unit := do
  if (← look 1) == ":" then node .labelledStmt do
    identifier
    expect ":"
    concurrent
  else
    let concurrentStart := (← get).output.size
    let postponed ← accept "postponed"
    match (← current).canonical with
    | "process" => do
      take
      if ← isAt "(" then node .sensitivityList do
        expect "("
        if !(← accept "all") then
          name
          while ← accept "," do name
        expect ")"
      discard (accept "is")
      declarations false
      expect "begin"
      sequentialStatements
      expect "end"
      if postponed then discard (accept "postponed")
      expect "process"
      optionalEndName
      expect ";"
      wrap concurrentStart .processStmt
    | "for" => node .forGenerate do
      take
      identifier
      expect "in"
      discreteOrChoice
      expect "generate"
      generateBody
      expect "end"
      expect "generate"
      optionalEndName
      expect ";"
    | "if" => conditional true
    | "case" => caseStatement true
    | "block" => node .blockStmt do
      take
      if ← isAt "(" then expect "("; expression; expect ")"
      discard (accept "is")
      if ← isAt "generic" then
        interfaceClause true
        if ← isAt "generic" then mapClause true; expect ";"
      if ← isAt "port" then
        interfaceClause false
        if ← isAt "port" then mapClause false; expect ";"
      declarations true
      expect "begin"
      concurrentStatements
      expect "end"
      expect "block"
      optionalEndName
      expect ";"
    | "entity" | "component" | "configuration" => node .instantiation do
      take
      name
      if ← isAt "generic" then mapClause true
      if ← isAt "port" then mapClause false
      expect ";"
    | "assert" => assertion; if postponed then flattenPostponed concurrentStart
    | "with" => selectedAssignment true; if postponed then flattenPostponed concurrentStart
    | _ =>
      simpleStatement true
      if postponed then
        let last := (← get).output.back!
        modify fun state => {state with output := state.output.pop}
        for child in last.children do modify fun state => {state with output := state.output.push child}
        wrap concurrentStart (last.kind?.getD .procedureCall)

private partial def generateBody : P Unit := do
  if ["signal", "constant", "variable", "type", "subtype", "component", "function", "procedure", "use", "disconnect", "group", "attribute", "alias"].contains (← current).canonical then
    declarations true
    expect "begin"
  else discard (accept "begin")
  concurrentStatements
  if (← isAt "end") && (← look 1) != "generate" then
    take
    optionalEndName
    expect ";"

end

private def parseFragment (fragment : Fragment) : P Unit := do
  match fragment with
  | .design =>
    while (← current).kind != .eof do node .designUnit do
      node .contextClause do
        while (← isAt "library") || (← isAt "use") ||
            ((← isAt "context") && (← look 2) != "is") do contextItem
      unit
  | .expression => expression
  | .declaration => declaration
  | .sequential => sequential
  | .concurrent => concurrent
  if (← current).kind != .eof then fail "unexpected trailing input"
  let eof ← current
  modify fun s => { s with output := s.output.push (.token eof) }

/-- Parse a complete fragment; no trailing input is ignored. -/
def parse (fragment : Fragment) (source : String) : Except Diagnostic Tree := do
  let tokens ← lex source
  let (_, state) ← (parseFragment fragment).run { tokens }
  let kind := match fragment with
    | .design => Kind.designFile
    | .expression => .expression
    | .declaration => .declarations
    | .sequential => .sequentialStatements
    | .concurrent => .concurrentStatements
  return .node kind state.output.toList

/-- Parse the contents of a top-level generic map using the same association
grammar as an entity instance. Reject a premature closing parenthesis and
any additional input. -/
def parseGenericActuals (source : String) : Except Diagnostic Tree := do
  let tokens ← lex ("(" ++ source ++ ")")
  let action : P Unit := do
    associations
    if (← current).kind != .eof then fail "unexpected input after generic map"
  let (_, state) ← action.run {tokens}
  return .node .instantiation [.node .genericMap state.output.toList]

def parseDesignFile := parse .design
def parseExpression := parse .expression
def parseDeclaration := parse .declaration
def parseSequential := parse .sequential
def parseConcurrent := parse .concurrent

end LeanVHDL.VHDLFrontEnd
