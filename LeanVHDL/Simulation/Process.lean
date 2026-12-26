/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Access
import LeanVHDL.Simulation.PortConversions
import LeanVHDL.Simulation.Subprogram
import LeanVHDL.Simulation.Execute
import LeanVHDL.Simulation.Force
import LeanVHDL.Simulation.Fixed

/-!
# Compiling VHDL processes for simulation

Process compilation binds signal references and driver IDs in the elaborated
hierarchy. The resulting instructions retain loop bodies, procedure calls and
waits so execution can resume at the next statement after a suspension.

Signal parameters designate the caller's signals. Local declarations,
variable parameters and loop bounds are evaluated when control reaches
them. A function call uses the same statement compiler as a process.
-/

namespace LeanVHDL.Simulation

open ResolvedCore hiding Value Expr
open ResolvedCore.Semantic

open Compiler

/-- A sensitivity list observes selected leaves or the attribute signal itself. -/
private def sensitivity (ctx : Context) (signals : List Expr) : Compile (List Nat) := do
  let selected ← signals.mapM (observe ctx 1024)
  return selected.flatMap (·.slots)

/-- Reassemble an observed signal from one immutable activation snapshot. -/
private def readObservation (source : Observation) (origin : Origin) (snapshot : Snapshot) :
    Result Value :=
  selectionValue source.shape (source.slots.map fun i => snapshot.history[i]!.current) origin

/-- Read exactly the selected elements from the activation snapshot. -/
private def readSignal (ctx : Context) (expr : Expr) : Compile ReadValue := do
  let source ← observe ctx 1024 expr
  return fun snapshot _ => liftM (readObservation source expr.origin snapshot)

/-- Evaluate a predefined operator. BIT and BOOLEAN have short-circuit
semantics for AND, NAND, OR and NOR (VHDL-2008 §9.2.2). -/
private def operation (library : Library) (op : String) (domain result : TypeId)
    (args : List ReadOperand) (origin : Origin) :
    ReadValue := fun values locals => do
  let inputs ← match args with
    | [left, right] => do
      let x ← left values locals
      if domain == Builtin.bit || domain == Builtin.boolean then
        if (x.value == boolValue false && (op == "and" || op == "nand")) ||
            (x.value == boolValue true && (op == "or" || op == "nor")) then
          pure [x, x]
        else pure [x, ← right values locals]
      else pure [x, ← right values locals]
    | _ => args.mapM (· values locals)
  let operands := inputs.map (·.value)
  if Numeric.handles op domain result then
    -- A wrapper can convert an unconstrained formal. The actual index
    -- bounds then exist only in the current call frame.
    let bounds : Option Numeric.Indexing := do
      let first ← inputs.head?
      let range ← first.indices.head?
      return {left := ← rank? range.left, ascending := range.direction == .to}
    match Numeric.evaluate op domain result operands bounds with
    | .error message => errorAt origin .invalidLiteral s!"{Numeric.packageName domain result}.{op}: {message}"
    | .ok outcome =>
      if let some message := outcome.message then
        recordMessage values.now (if outcome.kind == .reportError then .report else .assertion)
          (if outcome.kind == .warning then .warning else .error) message origin
      return outcome.value
  if isMatchingRelation op then
    let some (value, issue) := IEEE.matching op result operands
      | errorAt origin .invalidLiteral "invalid matching operands"
    if let some message := issue then
      recordMessage values.now .assertion .error message origin
    return value
  let some value := evalPredefined library op domain result operands
    | errorAt origin .invalidLiteral s!"cannot evaluate operation '{op}'"
  return value

/-- Compile locally static choices once. Null ranges match nothing, and a
validated others choice can only appear in the final alternative. -/
private def caseChoice (ctx : Context) (choice : Choice) : Result (Value → Bool) := do
  match choice with
  | .others => return fun _ => true
  | .value e =>
    let value ← Concurrent.evaluate ctx.kernel.design ctx.owner e
    return (· == value)
  | .range range =>
    let bounds ← Concurrent.evaluateBounds ctx.kernel.design ctx.owner range
    let some left := rank? bounds.left | errorAt range.left.origin .typeMismatch "non-discrete bound"
    let some right := rank? bounds.right | errorAt range.right.origin .typeMismatch "non-discrete bound"
    return fun v => (rank? v).any fun n =>
      if bounds.direction == .to then left ≤ n && n ≤ right else right ≤ n && n ≤ left
  | .field _ => errorAt {} .invalidCore "record field used as a case choice"

/-- Compile a nonrecursive call once. At a back edge capture the lexical
environment and delay compilation until the branch is actually taken.
Recursive calls share the implicit signals already allocated at the site. -/
private def prepareCall (ctx : Context) (id : DeclId)
    (build : Unit → Compile (EnterFrame × List Instruction)) :
    Compile (Array ImplicitSignal → Result (EnterFrame × List Instruction)) := do
  let behavior := ctx.kernel.design.program.behavior
  if let some body := behavior.bodyFor? id then
    if let .subprogram owner := body.owner then
      if ctx.calls.contains owner then
        return fun signals => do
          let (call, updated) ← (build ()).run signals
          if updated.size != signals.size then
            errorAt body.origin .unsupported "recursive call requires a new implicit signal"
          return call
  let call ← build ()
  return fun _ => pure call

/-- Evaluate the right side before storing any parts of an aggregate variable. -/
private def variableAssignment (compile : CompileOperand) (ctx : Context)
    (target value : Expr) : Compile Instruction := do
  let dest ← (Behavior.destinations target).mapM (captureVariable (contents compile) ctx)
  let rhs ← compile ctx value
  return .store fun snapshot locals => do
    let writes ← dest.mapM (· snapshot locals)
    let obj ← rhs snapshot locals
    if let [single] := writes then
      unless target.term matches .aggregate .. do
        single.subtype.checkDimensions obj.indices obj.components target.origin
    let parts ← distribute ctx.kernel.design.program.behavior.library target obj.value
    let mut next ← flushLocals locals
    for dest in writes, part in parts do next ← dest.write part next
    return next

/-- Compile the implicit sensitivity of a wait until condition and its optional timeout. -/
private def compileWait (read : CompileRead) (ctx : Context) (signals : List Expr)
    (condition timeout : Option Expr) : Compile Instruction := do
  let library := ctx.kernel.design.program.behavior.library
  let watched := if signals.isEmpty then
      condition.toList.flatMap (Concurrent.expressionSignals library 1024)
    else signals
  let ids ← sensitivity ctx watched
  let test ← condition.mapM (read ctx)
  return .suspend ids.eraseDups test (← timeout.mapM (delay read ctx))

/-- Native procedures execute directly. Other calls need a VHDL call frame. -/
private def nativeCall (compile : CompileOperand) (ctx : Context) (id : DeclId)
    (args : List Expr) (origin : Origin) : Compile (Option Instruction) := do
  let read := contents compile
  let library := ctx.kernel.design.program.behavior.library
  let decl := library.names.declarations[id.index]!
  if decl.predefined then
    if let some op := library.index.implicitOperators.find? (·.declaration == id) then
      if op.layout == .fileProcedure then return some (← fileProcedure compile ctx op.operator args origin)
      if op.layout == .deallocate then
        let [arg] := args | errorAt origin .invalidCore "invalid DEALLOCATE profile"
        return some (← dispose read ctx arg)
  if library.fixedScopes.contains decl.scope || library.floatScopes.contains decl.scope then
    return some (← arithmeticProcedure compile ctx id decl.name.spelling.toLower args origin)
  if let some name := textIOName? library id then
    return some (← TextIO.procedure read ctx name args origin)
  if let some action := environmentProcedure? library id then
    let status ← match args with
      | [] => pure none
      | [arg] =>
        -- The built-in has no call frame to check its INTEGER formal.
        let sid := library.types[Builtin.integer.index]!.firstSubtype
        some <$> read ctx {arg with term := .checkSubtype sid arg}
      | _ => errorAt origin .invalidCore "invalid STD.ENV argument count"
    return some (.terminate action status origin)
  return none

/-- Enter a loop using the parameter bounds evaluated at the current activation. -/
private def loopInstruction (read : CompileRead) (ctx : Context) (scope : ScopeId)
    (scheme : Behavior.LoopScheme) (block : List Instruction) : Compile Instruction := do
  match scheme with
  | .forever => return .repeatLoop scope none block
  | .while_ condition => return .repeatLoop scope (some (← read ctx condition)) block
  | .for_ id range => return .forLoop scope id (← readRange read ctx range) block

/-- Compile a call against the current frame. The continuation compiles
the callee with the remaining statement depth and its bound parameters. -/
private def callInstruction (compile : CompileOperand) (ctx : Context) (id : DeclId)
    (args : List Expr) (origin : Origin)
    (receiver : Option DeclId)
    (nested : Context → List Behavior.Statement → Compile (List Instruction)) : Compile Instruction := do
  if let some instruction ← nativeCall compile ctx id args origin then return instruction
  let prepare ← prepareCall ctx id fun _ => do
    let sub ← subprogram compile ctx id args origin receiver
    return (sub.enter, ← nested sub.context sub.body.statements)
  return .call prepare

/-- Compile each alternative with its static tests in declaration order. -/
private def caseInstruction (ctx : Context) (read : CompileRead) (matching : Bool)
    (selector : Expr) (alternatives : List Behavior.Alternative)
    (nested : List Behavior.Statement → Compile (List Instruction)) : Compile Instruction := do
  let evalSelector ← read ctx selector
  if matching then
    let plan ← liftM <| Behavior.Matching.compile ctx.kernel.design.program.behavior.library selector alternatives
    let checked : ReadValue := fun snapshot locals => do
      let value ← evalSelector snapshot locals
      liftM <| plan.check value selector.origin
      return value
    let arms ← (plan.arms.zip alternatives).mapM fun (arm, alt) => do
      return (Behavior.Matching.accepts arm, ← nested alt.statements)
    return .caseOf checked arms selector.origin
  let arms ← alternatives.mapM fun alternative => do
    let tests ← liftM <| alternative.choices.mapM (caseChoice ctx)
    let block ← nested alternative.statements
    return ((fun value => tests.any (· value)), block)
  return .caseOf evalSelector arms selector.origin

/-- Compile statement sequences without unrolling loops or evaluating actuals early. -/
private def statements (compile : CompileOperand) (ctx : Context) :
    Nat → List Behavior.Statement → Compile (List Instruction)
  | 0, body => errorAt (body.head?.map (·.origin) |>.getD {}) .unsupported
      "simulation statements exceed depth limit"
  | fuel + 1, body => do
    let read := contents compile
    let mut code : Array Instruction := #[]
    for stmt in body do
      match stmt.node with
      | .null_ | .assignSignal _ _ .unaffected => continue
      | .assignSignal target mode (.transactions elements) =>
        code := code.push (← assignment compile ctx target mode elements ctx.owner)
      | .force target mode value =>
        code := code.push (← forceAssignment compile ctx target mode (some value))
      | .release target mode =>
        code := code.push (← forceAssignment compile ctx target mode none)
      | .assignVariable target value =>
        code := code.push (← variableAssignment compile ctx target value)
      | .assert_ condition message severity =>
        code := code.push (.emit (some (← read ctx condition)) (← message.mapM (read ctx))
          (← severity.mapM (read ctx)) stmt.origin)
      | .report message severity =>
        code := code.push (.emit none (some (← read ctx message))
          (← severity.mapM (read ctx)) stmt.origin)
      | .case_ matching selector alternatives =>
        code := code.push (← caseInstruction ctx read matching selector alternatives (statements compile ctx fuel))
      | .branch condition yes no =>
        code := code.push (.branch (← read ctx condition)
          (← statements compile ctx fuel yes) (← statements compile ctx fuel no))
      | .wait signals condition timeout =>
        code := code.push (← compileWait read ctx signals condition timeout)
      | .loop_ scope scheme nested =>
        let inner := match scheme with
          | .for_ id _ => {ctx with loopParameters := id :: ctx.loopParameters}
          | _ => ctx
        let block ← statements compile inner fuel nested
        code := code.push (← loopInstruction read ctx scope scheme block)
      | .next_ scope condition =>
        code := code.push (.transfer scope true (← condition.mapM (read ctx)))
      | .exit_ scope condition =>
        code := code.push (.transfer scope false (← condition.mapM (read ctx)))
      | .return_ value =>
        code := code.push (.return_ (← value.mapM (compile ctx)))
      | .call id args =>
        code := code.push (← callInstruction compile ctx id args stmt.origin stmt.receiver
          (fun inner => statements compile inner fuel))
    return code.toList

/-- Read one dimension of an array parameter or a scalar subtype. -/
private def boundAttribute (range : Concurrent.Bounds) (name : String) (origin : Origin) :
    Result Value := do
  match name with
  | "left" => return range.left
  | "right" => return range.right
  | "ascending" => return boolValue (range.direction == .to)
  | "low" => return if range.direction == .to then range.left else range.right
  | "high" => return if range.direction == .to then range.right else range.left
  | "length" =>
    let some n := range.length | errorAt origin .typeMismatch "expected discrete bounds"
    return .number (Rat.ofInt n)
  | _ => errorAt origin .unsupported "unknown bound attribute"

/-- Predefined matrix equality compares lengths independently along
each axis. Any two null matrices of the same type are equal. -/
private def matrixEquality (op : String) (a b : ReadOperand) (origin : Origin) : ReadValue :=
  fun snapshot locals => do
    let x ← a snapshot locals
    let y ← b snapshot locals
    if x.indices.isEmpty || y.indices.isEmpty then
      errorAt origin .unsupported "matrix comparison requires concrete dimensions"
    let comparable := Concurrent.matchingDimensions x.indices y.indices (compareNull := true)
    return boolValue ((comparable && x.value == y.value) == (op == "="))

/-- Bind scalar subtype operations and static bounds to their nominal subtype. -/
private def subtypeAttribute (read : CompileRead) (ctx : Context) (e : Expr)
    (sid : SubtypeId) (name : String) (args : List Expr) : Compile ReadValue := do
  let library := ctx.kernel.design.program.behavior.library
  if scalarArgumentAttribute name then
    let [arg] := args | errorAt e.origin .invalidCore "expected a single attribute argument"
    let load ← read ctx arg
    let subtype ← Behavior.subtype library sid
    let constraint ← match subtype.constraint with
      | .scalar r => do
        let left ← read ctx r.left
        let right ← read ctx r.right
        pure (some (left, right, r.direction))
      | _ => pure none
    return fun snapshot locals => do
      let range ← constraint.mapM fun (left, right, direction) => do
        pure (ScalarInterval.mk (← left snapshot locals) (← right snapshot locals) direction)
      let value ← load snapshot locals
      let some result := scalarAttribute library subtype.base range name value
        | errorAt e.origin .typeMismatch s!"invalid {name} argument or result for prefix subtype"
      return result
  unless ["left", "right", "high", "low", "ascending", "length"].contains name do
    errorAt e.origin .unsupported "unsupported simulation subtype attribute"
  let value ← Concurrent.evaluate ctx.kernel.design ctx.owner e
  return fun _ _ => pure value

/-- Read bounds, driver state or history for a selected signal or object. -/
private def objectAttribute (compile : CompileOperand) (ctx : Context) (e : Expr)
    (base : Expr) (name : String) (args : List Expr) : Compile ReadValue := do
  let library := ctx.kernel.design.program.behavior.library
  if ["left", "right", "high", "low", "ascending", "length"].contains name then
    if let .array .. := library.types[base.type.index]!.shape then
      let dimension := ((args.head?.bind (staticValue library) >>= rank?).getD 1).toNat - 1
      let load ← compile ctx base
      return fun snapshot locals => do
        let obj ← load snapshot locals
        if let some range := obj.indices[dimension]? then
          return ← boundAttribute range name e.origin
        if name == "length" && dimension == 0 then
          if let .array items := obj.value then return .number items.length
        errorAt e.origin .unsupported "object bounds are unavailable"
    let some range := (valueBounds? ctx base).bind (·.scalarRange)
      | return fun _ _ => liftM <| Concurrent.evaluate ctx.kernel.design ctx.owner e
    return fun _ _ => liftM <| boundAttribute range name e.origin
  if isImplicitSignal e then return ← readSignal ctx e
  if name == "driving" || name == "driving_value" then
    let selected ← selection ctx base
    let indices ← driverIndices ctx selected e.origin
    return fun snapshot _ => do
      let values := indices.map (snapshot.drivers[·]!)
      if name == "driving" then return boolValue (values.all Option.isSome)
      let some driven := values.mapM id
        | errorAt e.origin .invalidDriver "DRIVING_VALUE read while driver is disconnected"
      liftM <| selectionValue (some selected.subtype) driven e.origin
  let source ← observe ctx 1024 base
  return ← historyAttribute source.slots source.shape name e.origin

/-- Bind built-in functions and primitive operators to their typed operands. -/
private def primitiveCall (compile : CompileOperand) (ctx : Context) (e : Expr)
    (callee : Callee) (arguments : List Expr) : Compile ReadValue := do
  let library := ctx.kernel.design.program.behavior.library
  let read := contents compile
  if let .declaration id := callee then
    if library.index.implicitOperators.any (fun op => op.declaration == id && op.layout == .endfile) then
      let [file] := arguments | errorAt e.origin .invalidCore "invalid ENDFILE profile"
      let handle ← fileHandle ctx file
      return fun _ locals => do return boolValue (← FileIO.atEnd (← handle locals) e.origin)
    if let some name := textIOName? library id then
      return ← TextIO.function read ctx name arguments e.origin
    if isNow library id then
      unless arguments.isEmpty && e.type == Builtin.time do
        errorAt e.origin .invalidCore "invalid STD.STANDARD.NOW profile"
      return fun snapshot _ => pure (.number snapshot.now.timeFs)
  let primitive ← match callee with
    | .primitive op => pure (some op)
    | .declaration id => do
      let .callable signature ← Behavior.binding library id
        | errorAt e.origin .invalidCore "missing subprogram binding"
      if !signature.pure_ && signature.primitive.isNone then
        errorAt e.origin .unsupported "impure function calls require side-effect handling"
      pure signature.primitive
  let some op := primitive | errorAt e.origin .invalidCore "missing function implementation"
  if ["rising_edge", "falling_edge"].contains op then
    let [arg] := arguments | errorAt e.origin .invalidCore "expected a clock argument"
    let [slot] := (← observe ctx 1024 arg).slots
      | errorAt e.origin .typeMismatch "expected a scalar clock signal"
    return edgeTest slot arg.type (op == "rising_edge") e.origin
  let domain := operationDomain arguments e.type
  if op == "=" || op == "/=" then
    if let .array (_ :: _ :: _) _ := library.types[domain.index]!.shape then
      let [left, right] := arguments | errorAt e.origin .invalidCore "expected two operands"
      return matrixEquality op (← compile ctx left) (← compile ctx right) e.origin
  return operation library op domain e.type (← arguments.mapM (compile ctx)) e.origin

/-- Compile scalar operations, signal reads and other expressions whose
result bounds do not depend on executing a user function. -/
private def plainExpression (compile : CompileOperand) (ctx : Context) (e : Expr) :
    Compile ReadValue := do
    let read := contents compile
    let design := ctx.kernel.design
    let owner := ctx.owner
    let library := design.program.behavior.library
    let shape := library.types[e.type.index]?.map NominalType.shape
    let composite := shape.any fun t => t matches .array .. | .record ..
    unless scalar library e.type || composite || shape.any (· matches .access _) do
      errorAt e.origin .unsupported "expected a scalar, array or record expression"
    match e.term with
    | .literal value => return fun _ _ => pure value
    | .nameOf .. =>
      let value ← Concurrent.evaluate design owner e
      return fun _ _ => pure value
    | .reference id =>
      if let .object obj ← Behavior.binding library id then
        if obj.parameterClass.getD obj.class_ == .signal then
          return ← readSignal ctx e
        unless [.constant, .generic_, .loopParameter].contains obj.class_ do
          errorAt e.origin .invalidBinding "object is unavailable in this frame"
      let value ← Concurrent.evaluate design owner e
      return fun _ _ => pure value
    | .field .. | .index .. | .slice .. => readSignal ctx e
    | .attribute_ (.subtype sid) name args =>
      subtypeAttribute read ctx e sid name args
    | .attribute_ (.value base) name args => objectAttribute compile ctx e base name args
    | .call callee arguments => primitiveCall compile ctx e callee arguments
    | _ => errorAt e.origin .unsupported "unsupported simulation expression"

/-- Record associations are already in field order. Bind each field
independently, as two fields of the same type can have different lengths. -/
private def recordOperand (subtype : Concurrent.SubtypeInstance) (values : List Operand)
    (origin : Origin) : Result Operand := do
  unless values.length == subtype.components.length do
    errorAt origin .invalidCore "incorrect record association count"
  let fields ← (subtype.components.zip values).mapM fun (f, v) => bindOperand f v origin
  return {value := .record (values.map (·.value)), components := fields}

/-- A sequence contributes its element type, while an individual association
supplies the entire element. Keep their common subtype after assembly. -/
private def arrayOperand (ctx : Context) (e : Expr) (items : List AggregateItem)
    (subtype : Concurrent.SubtypeInstance) (read : Nat → Runtime Operand) : Runtime Operand := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let indexBounds := fun (index : SubtypeId) => do
    let some range := (← Concurrent.specialize design ctx.owner index).scalarRange
      | errorAt e.origin .invalidCore "aggregate index subtype has no bounds"
    pure range
  let (order, operands, indices) ← Concurrent.arrayAssociations library e items subtype.indices
    design.limits.maxLeaves read (·.value) (fun index => liftM (indexBounds index))
  let entries := items.toArray
  let value ← Concurrent.assembleArray e.type indices.length entries order (operands.map (·.value)) e.origin
  let some element := subtype.components.head? | errorAt e.origin .invalidCore "missing array element"
  if element.needsBounds library then
    let mut child := element
    for i in order, obj in operands do
      if entries[i]!.value.type == e.type || indices.length > 1 then
        if let some component := obj.components.head? then child := child.fromActual component
      else child ← bindOperand child obj e.origin
    return {value, indices, components := [child]}
  return {value, indices, components := subtype.components}

/-- Read each expression once per covered position. Its value and subtype
remain together through the final element constraint checks. -/
private def aggregate (compile : CompileOperand) (ctx : Context) (e : Expr)
    (items : List AggregateItem) : Compile ReadOperand := do
  let library := ctx.kernel.design.program.behavior.library
  let sid := e.subtype.getD library.types[e.type.index]!.firstSubtype
  let (_, bounds) ← compileSubtype (contents compile) ctx sid
  let reads ← items.toArray.mapM (fun item => compile ctx item.value)
  return fun snapshot locals => do
    let subtype ← bounds snapshot locals
    let obj ← if let .record _ := library.types[e.type.index]!.shape then do
        let values ← reads.toList.mapM (· snapshot locals)
        liftM (recordOperand subtype values e.origin)
      else arrayOperand ctx e items subtype (fun i => reads[i]! snapshot locals)
    checkValue ctx (subtype.fillOpen obj.indices obj.components) e.origin obj.value
    return obj

/-- Preserve the index subtype and the bounds of a null right operand. -/
private def concatenationReader (compile : CompileOperand) (ctx : Context) (e : Expr)
    (arguments : List Expr) : Compile ReadOperand := do
  let design := ctx.kernel.design
  let library := ctx.kernel.design.program.behavior.library
  let .array [index] element := library.types[e.type.index]!.shape
    | errorAt e.origin .invalidCore "invalid concatenation result"
  let child ← Concurrent.specialize design ctx.owner element
  let some range := (← liftM (Concurrent.specialize design ctx.owner index)).scalarRange
    | errorAt e.origin .invalidCore "missing concatenation index range"
  let [left, right] ← arguments.mapM (compile ctx)
    | errorAt e.origin .invalidCore "concatenation requires two operands"
  return fun snapshot locals => do
    let a ← left snapshot locals
    let b ← right snapshot locals
    let some (.array xs) := concatenate e.type arguments [a.value, b.value]
      | errorAt e.origin .invalidCore "invalid concatenation operands"
    let bounds ← liftM (Concurrent.concatenationBounds range xs.length b.indices e.origin)
    let source := if arguments.head!.type == e.type && a.value == .array [] then 1 else 0
    let operand := if source == 0 then a else b
    let component := if arguments[source]!.type == e.type then
        child.fromActual (operand.components.headD child)
      else child.fillOpen operand.indices operand.components
    if child.needsBounds library then
      for x in xs do checkValue ctx component e.origin x
    return {value := .array xs, indices := [bounds], components := [component]}

/-- Logical operations on predefined arrays preserve the array operand's
bounds. Evaluate the operand once even for an impure function call. -/
private def logicalReader (compile : CompileOperand) (ctx : Context) (e : Expr)
    (args : List Expr) (op : String) (position : Nat) : Compile ReadOperand := do
  let library := ctx.kernel.design.program.behavior.library
  let readers ← args.mapM (compile ctx)
  return fun snapshot locals => do
    let operands ← readers.mapM (· snapshot locals)
    let some value := evalPredefined library op (operationDomain args e.type) e.type (operands.map (·.value))
      | errorAt e.origin .typeMismatch "invalid array logical operands"
    return {operands[position]! with value}

/-- Read each actual once. A binary array result retains the selected
operand's range, even if the two values are equal. A null reduction uses
the element subtype's bound, which can depend on an instance generic. -/
private def extremumReader (compile : CompileOperand) (ctx : Context) (e : Expr)
    (args : List Expr) (op : String) : Compile ReadOperand := do
  match args with
  | [a, b] =>
    let left ← compile ctx a
    let right ← compile ctx b
    return fun snapshot locals => do
      let x ← left snapshot locals
      let y ← right snapshot locals
      let some takeLeft := extremumLeft? op x.value y.value
        | errorAt e.origin .typeMismatch "invalid extremum operands"
      return if takeLeft then x else y
  | [arg] =>
    let load ← compile ctx arg
    let library := ctx.kernel.design.program.behavior.library
    let some (sid, attr) := extremumIdentity? library op arg.type
      | errorAt e.origin .invalidCore "missing array element subtype"
    let (_, bounds) ← compileSubtype (contents compile) ctx sid
    return fun snapshot locals => do
      let .array xs := (← load snapshot locals).value
        | errorAt e.origin .typeMismatch "expected an array for reduction"
      if xs.isEmpty then
        let some range := (← bounds snapshot locals).scalarRange
          | errorAt e.origin .invalidCore "missing element bounds"
        return {value := ← boundAttribute range attr e.origin}
      let some value := reduceExtremum op xs
        | errorAt e.origin .typeMismatch "invalid extremum reduction"
      return {value}
  | _ => errorAt e.origin .invalidCore "invalid extremum arity"

/-- A predefined shift retains the bounds of its left operand. -/
private def shiftReader (compile : CompileOperand) (ctx : Context) (e : Expr)
    (arguments : List Expr) (op : String) : Compile ReadOperand := do
  let library := ctx.kernel.design.program.behavior.library
  let [left, right] ← arguments.mapM (compile ctx)
    | errorAt e.origin .invalidCore "shift requires two operands"
  return fun snapshot locals => do
    let x ← left snapshot locals
    let distance ← right snapshot locals
    let some value := evalPredefined library op e.type e.type [x.value, distance.value]
      | errorAt e.origin .invalidLiteral "invalid shift operands"
    return {x with value}

/-- Evaluate a MATH_REAL operation and record its diagnostics at the call site. -/
private def mathReader (compile : CompileOperand) (ctx : Context) (e : Expr)
    (arguments : List Expr) (op : String) : Compile ReadOperand := do
  let first :: _ := arguments | errorAt e.origin .invalidCore "missing real operand"
  let reads ← arguments.mapM (compile ctx)
  return fun snapshot locals => do
    let values ← reads.mapM fun read => do return (← read snapshot locals).value
    match MathReal.evaluate op first.type values with
    | .error message => errorAt e.origin .invalidLiteral message
    | .ok out =>
      if let some message := out.message then
        recordMessage snapshot.now .assertion .error message e.origin
      return {value := .number out.value}

/-- Specialize package settings once and preserve each operand’s array bounds. -/
private def arithmeticReader (compile : CompileOperand) (ctx : Context) (e : Expr)
    (arguments : List Expr) (op : String)
    (pkg : Concurrent.ArithmeticPackage) (settings : List Expr) : Compile ReadOperand := do
  let design := ctx.kernel.design
  let library := ctx.kernel.design.program.behavior.library
  let generics ← liftM (settings.mapM (Concurrent.evaluate design ctx.owner))
  let inputs : List (Snapshot → Locals → Runtime Fixed.Input) ← arguments.mapM fun arg => do
    let load ← compile ctx arg
    return fun snapshot locals => do
      let obj ← load snapshot locals
      liftM (Concurrent.arithmeticInput library arg.type obj.value obj.indices arg.origin)
  return fun snapshot locals => do
    let actuals ← inputs.mapM (· snapshot locals)
    match pkg.evaluate library op e.type actuals generics with
    | .error message => errorAt e.origin .invalidLiteral s!"{pkg.name.toUpper}.{op}: {message}"
    | .ok out =>
      for (kind, message) in out.prior ++ out.message.toList.map (out.kind, ·) do
        let message := if message.startsWith "NUMERIC_STD." then message
          else s!":ieee:{pkg.name}:" ++ message
        recordMessage snapshot.now (if kind == .reportError then .report else .assertion)
          (if kind == .warning then .warning else .error) message e.origin
      return {value := out.value, indices := Concurrent.arithmeticIndices e.type out}

/-- Call a user function and check the returned value against its result subtype. -/
private def functionReader (compile : CompileOperand) (ctx : Context) (e : Expr)
    (arguments : List Expr) (id : DeclId) (sid : SubtypeId) : Compile ReadOperand := do
  let design := ctx.kernel.design
  let prepare ← prepareCall ctx id fun _ => do
    let sub ← subprogram compile ctx id arguments e.origin e.receiver
    return (sub.enter, ← statements compile sub.context 1024 sub.body.statements)
  let result ← Concurrent.specialize design ctx.owner sid
  return fun snapshot locals => do
    let (enter, code) ← prepare (← get).implicitSignals
    let obj ← runFunction enter code e.origin snapshot locals
    let concrete ← bindOperand result obj e.origin
    checkValue ctx concrete e.origin obj.value
    return Operand.ofSubtype obj.value concrete

/-- Evaluate the prefix and selectors when a dynamic selection executes. -/
private def selectionReader (compile : CompileOperand) (ctx : Context) (e : Expr) (base : Expr)
    (sid : SubtypeId) : Compile ReadOperand := do
  let library := ctx.kernel.design.program.behavior.library
  let read := contents compile
  let load ← compile ctx base
  if let .slice _ range := e.term then
    let endpoints ← readRange read ctx range
    return fun snapshot locals => do
      let obj ← load snapshot locals
      let [source] := obj.indices | errorAt e.origin .unsupported "expected vector bounds"
      let bounds ← endpoints snapshot locals
      let step ← SelectionStep.span source bounds e.origin
      return {obj with value := ← step.select obj.value e.origin, indices := [bounds]}
  let (_, bounds) ← compileSubtype read ctx sid
  let step ← match e.term with
    | .field _ field => do
      let field ← SelectionStep.recordField library base.type field e.origin
      pure fun (_ : Snapshot) (_ : Locals) (_ : Operand) => (pure field : Runtime SelectionStep)
    | .index _ indices => do
      let readers ← indices.mapM fun index => do return (← read ctx index, index.origin)
      pure fun snapshot locals obj => do
        let values ← readers.mapM fun (get, site) => do return (← get snapshot locals, site)
        liftM <| SelectionStep.index obj.indices values e.origin
    | _ => errorAt e.origin .invalidCore "expected an indexed or selected name"
  return fun snapshot locals => do
    let obj ← load snapshot locals
    let part ← step snapshot locals obj
    let actual := match part with
      | .field pos => obj.components[pos]?
      | .element _ => obj.components.head?
      | .slice .. => none
    let subtype ← match actual with
      | some child => pure child
      | none => bounds snapshot locals
    return Operand.ofSubtype (← part.select obj.value e.origin) subtype

/-- Supply bounds for aliases, numeric results and statically constrained expressions. -/
private def boundedReader (compile : CompileOperand) (ctx : Context) (e : Expr) : Compile ReadOperand := do
  let design := ctx.kernel.design
  let library := ctx.kernel.design.program.behavior.library
  let boundSignal := (denotedObject e).any fun id =>
    (ctx.aliases.lookup id).isSome || (ctx.inputs.lookup id).isSome
  if isImplicitSignal e || (boundSignal && Concurrent.staticName 1024 e) then
    let source ← observe ctx 1024 e
    return fun snapshot _ => do
      let value ← readObservation source e.origin snapshot
      if let some shape := source.shape then return Operand.ofSubtype value shape
      return {value}
  let get ← plainExpression compile ctx e
  if Concurrent.producesText library e then
    return fun snapshot locals => do
      let value ← get snapshot locals
      let .array xs := value | errorAt e.origin .invalidCore "expected a STRING result"
      return {value, indices := [Concurrent.textBounds xs.length]}
  if Builtin.numericVector e.type then
    if let .call (.declaration id) _ := e.term then
      if let .callable signature ← Behavior.binding library id then
        if let some op := signature.primitive.filter (· != "&") then
          return fun snapshot locals => do
            let value ← get snapshot locals
            let .array xs := value | errorAt e.origin .invalidCore "expected a numeric vector"
            return {value, indices := [Concurrent.numericBounds op xs.length]}
  if library.types[e.type.index]!.shape matches .array .. | .record .. then
    if let some subtype := (Concurrent.inferExpressionSubtype design ctx.owner e).toOption then
      return fun snapshot locals => do return Operand.ofSubtype (← get snapshot locals) subtype
  return fun snapshot locals => do return {value := ← get snapshot locals}

/-- Choose a reader by the resolved callee. User functions and predefined
operations with operand-dependent bounds must return the full operand. -/
private def callReader (compile : CompileOperand) (ctx : Context) (e : Expr)
    (id : DeclId) (arguments : List Expr) (sid : SubtypeId) : Compile ReadOperand := do
  let library := ctx.kernel.design.program.behavior.library
  if let .callable signature ← Behavior.binding library id then
    if signature.primitive == some "&" then
      return ← concatenationReader compile ctx e arguments
    if let some op := signature.primitive then
      if isExtremum op && library.names.declarations[id.index]!.predefined then
        return ← extremumReader compile ctx e arguments op
      if let some pos := Concurrent.logicalRangeSource library id op e.type arguments then
        return ← logicalReader compile ctx e arguments op pos
      if isPredefinedShift op && library.names.declarations[id.index]!.predefined then
        return ← shiftReader compile ctx e arguments op
      if MathReal.owns library id then return ← mathReader compile ctx e arguments op
      if let some (pkg, settings) := Concurrent.arithmeticSettings library id then
        return ← arithmeticReader compile ctx e arguments op pkg settings
    if signature.primitive.isNone && !nativeProcedure library id &&
        (textIOName? library id).isNone && !isNow library id then
      return ← functionReader compile ctx e arguments id sid
  boundedReader compile ctx e

/-- Compile a single operation using the typed readers for its children. -/
private def operationReader (compile : CompileOperand) (ctx : Context) (e : Expr) : Compile ReadOperand := do
  let read := contents compile
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let sid := e.subtype.getD library.types[e.type.index]!.firstSubtype
  match e.term with
  | .reference id =>
    if (ctx.objects.lookup id).isSome || ctx.loopParameters.contains id then
      return fun _ locals => do
        ctx.local (← currentLocals locals) id e.origin
  | .allocate sid init => return ← allocator compile ctx e sid init
  | .dereference base =>
    let load ← read ctx base
    return fun snapshot locals => do return (← designated (← load snapshot locals) e.origin).2
  | .aggregate items => return ← aggregate compile ctx e items
  | .call (.declaration id) arguments => return ← callReader compile ctx e id arguments sid
  | .arrayView _ inner | .convert _ inner | .checkSubtype _ inner | .qualify _ inner =>
    let load ← compile ctx inner
    let (_, bounds) ← compileSubtype read ctx sid
    return fun snapshot locals => do
      let obj ← load snapshot locals
      let value := if e.term matches .convert .. then convertValue library e.type obj.value else obj.value
      let subtype ← bindOperand (← bounds snapshot locals) obj e.origin
      checkValue ctx subtype e.origin value
      return Operand.ofSubtype value subtype
  | .field base _ | .index base _ | .slice base _ =>
    let signal := (denotedObject base).any fun (id : DeclId) => match library.bindings[id.index]?.join with
      | some (.object obj) => obj.parameterClass.getD obj.class_ == .signal
      | _ => false
    unless isImplicitSignal e || (signal && Concurrent.staticName 1024 e) do
      return ← selectionReader compile ctx e base sid
  | _ => pure ()
  boundedReader compile ctx e

/-- Preserve actual index ranges through calls, selections and casts.
Each expression runs once, even when both its bounds and contents are used. -/
private def expression (ctx : Context) : Nat → Expr → Compile ReadOperand
  | 0, e => errorAt e.origin .unsupported "simulation expression exceeds depth limit"
  | fuel + 1, e => do
    let compile : CompileOperand := fun c => expression c fuel
    let load ← operationReader compile ctx e
    let library := ctx.kernel.design.program.behavior.library
    unless library.types[e.type.index]?.any (·.shape == .real) do return load
    return fun snapshot locals => do
      let obj ← load snapshot locals
      match Binary64.typed library e.type obj.value with
      | .ok value => return {obj with value}
      | .error message => errorAt e.origin .invalidLiteral message

/-- Conditional and selected assignments lower to branches with a common
target. When GUARD is false even the selector must remain unevaluated. -/
private def commonTarget : Nat → List Behavior.Statement → Option Expr
  | 0, _ | _, [] => none
  | fuel+1, stmt :: rest =>
    match stmt.node with
    | .assignSignal target .. => some target
    | .branch _ yes no => commonTarget fuel (yes ++ no ++ rest)
    | .case_ _ _ alts => commonTarget fuel (alts.flatMap (·.statements) ++ rest)
    | _ => commonTarget fuel rest

/-- A sensitized process ends with an implicit wait. An unsensitized process
instead suspends at the waits in its own body or in called procedures. -/
private def compileProcess (kernel : Kernel) (pid : ProcessId) : Compile ProcessState := do
  let design := kernel.design
  let some process := design.processes[pid.index]? | errorAt {} .invalidCore "unknown process"
  let program := design.program.behavior
  let ctx : Context := {kernel, pid, owner := process.owner}
  let compile : CompileOperand := fun c => expression c 1024
  let compileBody (ctx : Context) (locals : Locals) (origin : Origin)
      (body : List Behavior.Statement) (guard : Option DeclId := none) : Compile ProcessState := do
    let postponed := process.postponed
    let mut code ← statements compile ctx 1024 body
    if let some id := guard then
      let some target := commonTarget 1024 body | errorAt origin .invalidCore "missing guarded target"
      let test ← readSignal ctx {type := Builtin.boolean, term := .reference id, origin}
      code := [.branch test code [← disconnect (contents compile) ctx target]]
    let ids ← match process.sensitivity with
      | .explicit signals => sensitivity ctx signals
      | .all =>
        let .body scope := process.code | errorAt origin .invalidCore "missing explicit process scope"
        sensitivity ctx (← Concurrent.allSensitivity program scope body)
      | .absent => return {origin, postponed, locals, body := code}
    return {origin, postponed, locals, body := code ++ [.suspend ids.eraseDups none none]}
  match process.code with
  | .body scope =>
    let some body := program.bodies.find? (·.scope == scope)
      | errorAt {} .invalidCore "missing process body"
    let (nested, locals) ← processLocals ctx
    compileBody nested locals body.origin body.statements
  | .equivalent stmt guard =>
    compileBody ctx [] stmt.origin [stmt] guard
  | .association _ target actual =>
    let .explicit signals := process.sensitivity
      | errorAt target.origin .invalidCore "missing association sensitivity"
    let inputs ← sensitivity {ctx with owner := actual.owner} signals
    let assign ← assignment compile ctx target .transport [{value := actual.expression}] actual.owner
    return {origin := target.origin, body := [assign, .suspend inputs.eraseDups none none]}

/-- Parents precede children in the hierarchy. Compile each guard after
its dependencies, including any newly registered attributes. Forward the
result through direct input connections before visiting child guards. -/
private def compileGuards (kernel : Kernel) : Compile (Array ImplicitUpdate) := do
  let design := kernel.design
  let mut plan := #[]
  let mut ports : Std.HashMap Nat (List Nat) := {}
  if design.instances.any (·.guard.isSome) then
    for route in kernel.routes, slot in [:kernel.routes.size] do
      if let some parent := route.input then
        ports := ports.insert parent (slot :: ports.getD parent [])
  for inst in design.instances, i in [:design.instances.size] do
    let some (id, condition) := inst.guard | continue
    let owner : InstanceId := ⟨i⟩
    let some obj := Concurrent.findObject design owner id
      | errorAt condition.origin .invalidCore "implicit GUARD object missing"
    let slot := kernel.offsets[obj.index]!
    let ctx : Context := {kernel, owner, pid := ⟨design.processes.size⟩}
    let start := (← get).size
    let read ← contents (fun c => expression c 1024) ctx condition
    let names := Concurrent.expressionSignals design.program.behavior.library 1024 condition
    let sources ← sensitivity ctx names
    for j in [start:(← get).size] do plan := plan.push (ImplicitUpdate.attribute_ j)
    plan := plan.push (.guard_ slot sources.eraseDups read inst.path)
    let mut work := [slot]
    for _ in [:kernel.routes.size] do
      let parent :: rest := work | break
      work := rest
      for child in ports.getD parent [] do
        plan := plan.push (.input child parent)
        work := child :: work
  return plan

/-- Initializers can allocate or call methods. Run them in elaboration
order exactly once, before the first activation of any process. -/
abbrev Initialize := Snapshot → Array ProcessState → Runtime (Array ProcessState)

/-- Process locals have a persistent frame. Files and protected objects also
exist outside processes, including in packages and empty architectures. -/
private def initializers (kernel : Kernel) (resources : Bool) : Compile Initialize := do
  let design := kernel.design
  let library := design.program.behavior.library
  let compile : CompileOperand := fun c => expression c 1024
  let mut steps : Array (Nat × (Snapshot → Locals → Runtime Locals)) := #[]
  for obj in design.objects, index in [:design.objects.size] do
    if obj.initial.isSome || ![.variable, .file].contains obj.class_ then continue
    if obj.class_ == .file && design.initialFiles.isSome then continue
    let id := obj.declaration
    if (textIOName? library id).isSome then continue
    let .object source ← Behavior.binding library id | continue
    if source.initial.isNone != resources then continue
    let pid := design.processes.findIdx (·.owner == obj.owner)
    let (ctx, _) ← processLocals {kernel, pid := ⟨pid⟩, owner := obj.owner}
    if let some e := source.initial then
      let load ← compile ctx e
      steps := steps.push (pid, fun snapshot locals => do
        let value ← load snapshot locals
        checkValue ctx obj.subtype e.origin value.value
        let current ← flushLocals locals
        return current.modify (current.findIdx (·.1 == id)) fun _ =>
          (id, Operand.ofSubtype value.value obj.subtype))
    else
      let setup ← staticObject compile ctx source ⟨index⟩
      steps := steps.push (pid, fun snapshot locals => do
        setup (Concurrent.objectHandle index) snapshot locals
        flushLocals locals)
  return fun snapshot processes => do
    let mut result := processes
    for (pid, step) in steps do
      let locals ← step snapshot ((result[pid]?.map (·.locals)).getD [])
      if pid < result.size then result := result.modify pid fun process => {process with locals}
    return result

/-- Compile every process in elaboration order, then freeze the shared
attribute registry for initialization and subsequent simulation cycles. -/
def prepareProcesses (kernel : Kernel) :
    Result (Kernel × Array ProcessState × Initialize × Initialize) := do
  let (guards, registry) ← (compileGuards kernel).run #[]
  let ids := Array.range kernel.design.processes.size
  let (resources, files) ← (initializers kernel true).run registry
  let (setup, locals) ← (initializers kernel false).run files
  let (kernel, initialRegistry) ← (compileTransfers (fun c => expression c 1024) kernel).run locals
  let (processes, implicitSignals) ← (ids.mapM fun i => compileProcess kernel ⟨i⟩).run initialRegistry
  let mut implicitUpdates := guards
  for i in [registry.size:implicitSignals.size] do
    implicitUpdates := implicitUpdates.push (.attribute_ i)
  return ({kernel with implicitSignals, implicitUpdates}, processes, resources, setup)

end LeanVHDL.Simulation
