/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.Simulation.Bindings
import LeanVHDL.Simulation.Execute
import LeanVHDL.Simulation.Projection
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

/-- Find the driver's identity for each target leaf within this process. -/
private def driverIndices (ctx : Context) (selected : Concurrent.Selected) (origin : Origin) :
    Result (List Nat) :=
  selected.leaves.mapM fun leaf => do
    let route := ctx.kernel.routes[ctx.kernel.slot leaf]!
    let some index := route.drivers.find? (fun i => ctx.kernel.design.drivers[i]!.process == ctx.pid)
      | errorAt origin .invalidDriver "process has no driver for the selected signal"
    return index

/-- Read exactly the selected elements from the activation snapshot. -/
private def readSignal (ctx : Context) (expr : Expr) : Compile ReadValue := do
  let source ← observe ctx 1024 expr
  return fun snapshot _ => do
    let values := source.slots.map fun i => snapshot.history[i]!.current
    liftM <| selectionValue source.shape values expr.origin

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
  let some value := evalOperation library op domain result operands
    | errorAt origin .invalidLiteral s!"cannot evaluate operation '{op}'"
  return value

/-- A delay must be an exact, nonnegative number of femtoseconds. -/
private def delay (read : CompileRead) (ctx : Context) (e : Expr) :
    Compile (Snapshot → Locals → Runtime Nat) := do
  let duration ← read ctx e
  return fun values locals => do
    let .number n ← duration values locals
      | errorAt e.origin .typeMismatch "expected a physical delay"
    let some duration := Duration.ofRat? n .fs
      | errorAt e.origin .invalidLiteral "expected a nonnegative whole number of femtoseconds"
    return duration.timeFs

/-- Capture each waveform once, then project its transactions onto the driver
of each scalar element. Array positions follow the target’s declared direction. -/
private def assignment (compile : CompileOperand) (ctx : Context) (target : Expr) (mode : Behavior.DelayMode)
    (elements : List Behavior.Transaction) (rhsOwner : InstanceId) : Compile Instruction := do
  let design := ctx.kernel.design
  let read := contents compile
  let destinations ← (Behavior.destinations target).mapM (signalTarget read ctx 1024)
  let inputs ← elements.mapM fun tx => do
    let some value := tx.value
      | errorAt target.origin .unsupported "disconnection transactions are pending"
    return (← compile {ctx with owner := rhsOwner} value, ← tx.after.mapM (delay read ctx))
  let reject : Option (Snapshot → Locals → Runtime Nat) ← match mode with
    | .transport => pure (some (fun _ _ => pure 0))
    | .inertial limit => limit.mapM (delay read ctx)
  return .assign fun values locals => do
    let selected ← destinations.mapM (· values locals)
    let indices := (← selected.mapM (fun part => driverIndices ctx part target.origin)).flatten
    let now := values.now.timeFs
    let mut updates : Array Transaction := #[]
    for (read, duration) in inputs do
      let operand ← read values locals
      if let [single] := selected then
        unless target.term matches .aggregate .. do
          discard <| withBounds single.subtype operand.indices target.origin
      let parts ← distribute design.program.behavior.library target operand.value
      let mut flat := #[]
      for part in parts, destination in selected do
        unless Concurrent.valueInSubtype design.program.behavior.library 1024 destination.subtype part do
          errorAt target.origin .typeMismatch "assigned value violates the signal subtype"
        flat := flat ++ (← Concurrent.flattenValue 1024 destination.subtype part).toArray
      unless flat.size == indices.length do
        errorAt target.origin .invalidCore "driver count differs from the assigned scalar count"
      let timeFs := now + (← duration.mapM (· values locals)).getD 0
      if updates.back?.any (·.timeFs ≥ timeFs) then
        errorAt target.origin .invalidLiteral "waveform times must increase strictly"
      updates := updates.push {timeFs, value := .array flat.toList}
    let some first := updates[0]? | errorAt target.origin .invalidCore "empty waveform"
    let initial := first.timeFs - now
    let rejection := (← reject.mapM (· values locals)).getD initial
    if rejection > initial then
      errorAt target.origin .invalidLiteral "rejection limit exceeds the first delay"
    let mut queues := Array.replicate indices.length []
    for tx in updates do
      let items := match tx.value with
        | .array elements => elements
        | value => [value]
      for value in items, i in [:items.length] do
        queues := queues.modify i ({tx with value} :: ·)
    -- An impure operand may already have scheduled transactions.
    let mut result := (← get).pending
    for index in indices, queue in queues do
      let first :: later := queue.reverse
        | errorAt target.origin .invalidCore "missing element transaction"
      let waveform := Transaction.project (result.getD index []) first later rejection
      result := result.insert index waveform
    modify fun state => {state with pending := result}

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
      | .assignVariable target value =>
        let dest ← (Behavior.destinations target).mapM (variableTarget read ctx)
        let rhs ← read ctx value
        code := code.push (.store fun snapshot locals => do
          let writes ← dest.mapM (· snapshot locals)
          let parts ← distribute ctx.kernel.design.program.behavior.library target (← rhs snapshot locals)
          let mut next ← flushLocals locals
          for write in writes, part in parts do next ← write part next
          return next)
      | .assert_ condition message severity =>
        code := code.push (.emit (some (← read ctx condition)) (← message.mapM (read ctx))
          (← severity.mapM (read ctx)) stmt.origin)
      | .report message severity =>
        code := code.push (.emit none (some (← read ctx message))
          (← severity.mapM (read ctx)) stmt.origin)
      | .case_ selector alternatives =>
        let arms ← alternatives.mapM fun alternative => do
          let tests ← liftM <| alternative.choices.mapM (caseChoice ctx)
          let block ← statements compile ctx fuel alternative.statements
          return ((fun value => tests.any (· value)), block)
        code := code.push (.caseOf (← read ctx selector) arms selector.origin)
      | .branch condition yes no =>
        code := code.push (.branch (← read ctx condition)
          (← statements compile ctx fuel yes) (← statements compile ctx fuel no))
      | .wait signals condition timeout =>
        let library := ctx.kernel.design.program.behavior.library
        let watched := if signals.isEmpty then
            condition.toList.flatMap (Concurrent.expressionSignals library 1024)
          else signals
        let ids ← sensitivity ctx watched
        let test ← condition.mapM (read ctx)
        code := code.push (.suspend ids.eraseDups test (← timeout.mapM (delay read ctx)))
      | .loop_ scope scheme nested =>
        let inner := match scheme with
          | .for_ id _ => {ctx with loopParameters := id :: ctx.loopParameters}
          | _ => ctx
        let block ← statements compile inner fuel nested
        match scheme with
        | .forever => code := code.push (.repeatLoop scope none block)
        | .while_ condition =>
          code := code.push (.repeatLoop scope (some (← read ctx condition)) block)
        | .for_ id range =>
          code := code.push (.forLoop scope id (← readRange read ctx range) block)
      | .next_ scope condition =>
        code := code.push (.transfer scope true (← condition.mapM (read ctx)))
      | .exit_ scope condition =>
        code := code.push (.transfer scope false (← condition.mapM (read ctx)))
      | .return_ value =>
        code := code.push (.return_ (← value.mapM (compile ctx)))
      | .call id args =>
        let library := ctx.kernel.design.program.behavior.library
        let decl := library.names.declarations[id.index]!
        if library.fixedScopes.contains decl.scope || library.floatScopes.contains decl.scope then
          code := code.push (← arithmeticProcedure compile ctx id decl.name.spelling.toLower args stmt.origin)
          continue
        if let some name := textIOName? library id then
          code := code.push (← TextIO.procedure read ctx name args stmt.origin)
          continue
        if let some action := environmentProcedure? library id then
          let status ← match args with
            | [] => pure none
            | [arg] =>
              -- The built-in has no call frame to check its INTEGER formal.
              let sid := library.types[Builtin.integer.index]!.firstSubtype
              some <$> read ctx {arg with term := .checkSubtype sid arg}
            | _ => errorAt stmt.origin .invalidCore "invalid STD.ENV argument count"
          code := code.push (.terminate action status stmt.origin)
          continue
        let prepare ← prepareCall ctx id fun _ => do
          let sub ← subprogram compile ctx id args stmt.origin
          return (sub.enter, ← statements compile sub.context fuel sub.body.statements)
        code := code.push (.call prepare)
      | _ => errorAt stmt.origin .unsupported "unsupported sequential statement during simulation"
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

/-- Format the supported scalar IMAGE attributes as VHDL STRING values.
Character literals retain their quotes and ordinary identifiers use lower case. -/
private def scalarImage (library : Library) (type : TypeId) (value : Value) (origin : Origin) :
    Result Value := do
  let text ← match library.types[type.index]!.shape, value with
    | .enumeration entries, .enumeration i => do
      let some literal := entries[i]? | errorAt origin .invalidLiteral "invalid IMAGE argument"
      match literal with
      | .identifier (.basic name) => pure name.toLower
      | _ => pure literal.spelling
    | .integer, .number n => do
      unless n.den == 1 do errorAt origin .typeMismatch "nonintegral integer IMAGE argument"
      pure (toString n.num)
    | .real, .number n => pure (Decimal.scientific n)
    | .physical _, .number n => do
      unless type == Builtin.time do
        errorAt origin .unsupported "IMAGE of a user-defined physical type"
      unless n.den == 1 do errorAt origin .typeMismatch "fractional femtoseconds in TIME'IMAGE"
      pure s!"{n.num} fs"
    | _, _ => errorAt origin .unsupported "unsupported scalar IMAGE argument"
  return .array (text.toList.map fun ch => .enumeration ch.toNat)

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
    unless scalar library e.type || composite || isLine library e.type do
      errorAt e.origin .unsupported "expected a scalar, array or record expression"
    match e.term with
    | .literal value => return fun _ _ => pure value
    | .reference id =>
      if let .object obj ← Behavior.binding library id then
        if obj.parameterClass.getD obj.class_ == .signal then
          return ← readSignal ctx e
        unless [.constant, .generic_, .loopParameter].contains obj.class_ do
          errorAt e.origin .unsupported "shared variables are not supported"
      let value ← Concurrent.evaluate design owner e
      return fun _ _ => pure value
    | .allocate _ (some initial) =>
      -- A TEXTIO LINE owns a string value. Evaluate the qualified
      -- initializer once, before replacing the previous line.
      unless isLine library e.type do
        errorAt e.origin .unsupported "only STD.TEXTIO.LINE allocation is supported"
      return ← read ctx initial
    | .dereference base =>
      unless isLine library base.type do
        errorAt e.origin .unsupported "only STD.TEXTIO.LINE can be dereferenced"
      let load ← read ctx base
      return fun snapshot locals => do
        let value ← load snapshot locals
        if value == .null_ then errorAt e.origin .typeMismatch "dereference of a null LINE"
        return value
    | .field .. | .index .. | .slice .. => readSignal ctx e
    | .attribute_ (.subtype _) "image" [arg] =>
      let read ← read ctx arg
      return fun snapshot locals => do
        liftM <| scalarImage library arg.type (← read snapshot locals) e.origin
    | .attribute_ (.subtype sid) name args =>
      if ["pos", "val", "succ", "pred", "leftof", "rightof"].contains name then
        let [arg] := args | errorAt e.origin .invalidCore "expected a single attribute argument"
        let load ← read ctx arg
        return fun snapshot locals => do
          let operand := {arg with term := .literal (← load snapshot locals), staticness := .local}
          let attr := {e with term := .attribute_ (.subtype sid) name [operand], staticness := .local}
          let some result := staticValue library attr
            | errorAt e.origin .typeMismatch s!"{name} result outside the base type"
          return result
      unless ["left", "right", "high", "low", "ascending", "length"].contains name do
        errorAt e.origin .unsupported "unsupported simulation subtype attribute"
      let value ← Concurrent.evaluate design owner e
      return fun _ _ => pure value
    | .attribute_ (.value base) name args =>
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
          | return fun _ _ => liftM <| Concurrent.evaluate design owner e
        return fun _ _ => liftM <| boundAttribute range name e.origin
      if isImplicitSignal e then return ← readSignal ctx e
      if name == "driving_value" then
        let selected ← selection ctx base
        let indices ← driverIndices ctx selected e.origin
        return fun snapshot _ => liftM <| selectionValue (some selected.subtype) (indices.map (snapshot.drivers[·]!)) e.origin
      let source ← observe ctx 1024 base
      return ← historyAttribute source.slots source.shape name e.origin
    | .call callee arguments =>
      if let .declaration id := callee then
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
    | _ => errorAt e.origin .unsupported "unsupported simulation expression"

/-- An array or record association is evaluated once per covered position.
The order is computed from bounds before running any element readers. -/
private def aggregate (compile : CompileOperand) (ctx : Context) (e : Expr)
    (items : List AggregateItem) : Compile ReadOperand := do
  let design := ctx.kernel.design
  let library := design.program.behavior.library
  let sid := e.subtype.getD library.types[e.type.index]!.firstSubtype
  let (_, bounds) ← compileSubtype (contents compile) ctx sid
  let reads ← items.toArray.mapM (fun item => contents compile ctx item.value)
  return fun snapshot locals => do
    let subtype ← bounds snapshot locals
    let value ← if let .record _ := library.types[e.type.index]!.shape then do
        pure (Value.record (← reads.toList.mapM (· snapshot locals)))
      else do
        let order ← Concurrent.aggregateOrder library e.type items subtype.indices design.limits.maxLeaves e.origin
        let values ← order.toList.mapM fun i => reads[i]! snapshot locals
        liftM <| Concurrent.assembleArray e.type subtype.indices.length items.toArray order values e.origin
    checkValue ctx subtype e.origin value
    return {value, indices := subtype.indices}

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
          let some value := (← currentLocals locals).lookup id | errorAt e.origin .invalidCore "unbound local object"
          return value
    | .aggregate items => return ← aggregate compile ctx e items
    | .call (.declaration id) arguments =>
      if let .callable signature ← Behavior.binding library id then
        if signature.primitive == some "&" then
          let .array [index] _ := library.types[e.type.index]!.shape
            | errorAt e.origin .invalidCore "invalid concatenation result"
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
            return {value := .array xs, indices := [bounds]}
        if let some op := signature.primitive then
          if isPredefinedShift op && library.names.declarations[id.index]!.predefined then
            let [left, right] ← arguments.mapM (compile ctx)
              | errorAt e.origin .invalidCore "shift requires two operands"
            return fun snapshot locals => do
              let x ← left snapshot locals
              let distance ← right snapshot locals
              let some value := evalOperation library op e.type e.type [x.value, distance.value]
                | errorAt e.origin .invalidLiteral "invalid shift operands"
              return {x with value}
          if MathReal.owns library id then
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
          if let some (pkg, settings) := Concurrent.arithmeticSettings library id then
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
        if signature.primitive.isNone && !nativeProcedure library id &&
            (textIOName? library id).isNone && !isNow library id then
          let prepare ← prepareCall ctx id fun _ => do
            let sub ← subprogram compile ctx id arguments e.origin
            return (sub.enter, ← statements compile sub.context 1024 sub.body.statements)
          let result ← Concurrent.specialize design ctx.owner sid
          return fun snapshot locals => do
            let (enter, code) ← prepare (← get).implicitSignals
            let obj ← runFunction enter code e.origin snapshot locals
            let concrete ← withBounds result obj.indices e.origin
            checkValue ctx concrete e.origin obj.value
            return {obj with indices := concrete.indices}
    | .arrayView _ inner | .convert _ inner | .checkSubtype _ inner | .qualify _ inner =>
      let load ← compile ctx inner
      let (_, bounds) ← compileSubtype read ctx sid
      return fun snapshot locals => do
        let obj ← load snapshot locals
        let value := if e.term matches .convert .. then convertValue library e.type obj.value else obj.value
        let subtype ← withBounds (← bounds snapshot locals) obj.indices e.origin
        checkValue ctx subtype e.origin value
        return {value, indices := subtype.indices}
    | .field base _ | .index base _ | .slice base _ =>
      let signal := (denotedObject base).any fun (id : DeclId) => match library.bindings[id.index]?.join with
        | some (.object obj) => obj.parameterClass.getD obj.class_ == .signal
        | _ => false
      unless signal && Concurrent.staticName 1024 e do
        let load ← compile ctx base
        if let .slice _ range := e.term then
          let endpoints ← readRange read ctx range
          return fun snapshot locals => do
            let obj ← load snapshot locals
            let [source] := obj.indices | errorAt e.origin .unsupported "expected vector bounds"
            let bounds ← endpoints snapshot locals
            let step ← SelectionStep.span source bounds e.origin
            return {value := ← step.select obj.value e.origin, indices := [bounds]}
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
          return {value := ← part.select obj.value e.origin, indices := (← bounds snapshot locals).indices}
    | _ => pure ()
    if let .reference id := e.term then
      if let some view := ctx.aliases.lookup id then
        let get ← readSignal ctx e
        return fun snapshot locals => do
          return {value := ← get snapshot locals, indices := view.subtype.indices}
    let get ← plainExpression compile ctx e
    if Builtin.numericVector e.type then
      if let .call (.declaration id) _ := e.term then
        if let .callable signature ← Behavior.binding library id then
          if let some op := signature.primitive.filter (· != "&") then
            return fun snapshot locals => do
              let value ← get snapshot locals
              let .array xs := value | errorAt e.origin .invalidCore "expected a numeric vector"
              return {value, indices := [Concurrent.numericBounds op xs.length]}
    let indices := if library.types[e.type.index]!.shape matches .array .. then
        ((Concurrent.inferExpressionSubtype design ctx.owner e).toOption.map (·.indices)).getD []
      else []
    return fun snapshot locals => do return {value := ← get snapshot locals, indices}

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

/-- A sensitized process ends with an implicit wait. An unsensitized process
instead suspends at the waits in its own body or in called procedures. -/
private def compileProcess (kernel : Kernel) (pid : ProcessId) : Compile ProcessState := do
  let design := kernel.design
  let some process := design.processes[pid.index]? | errorAt {} .invalidCore "unknown process"
  let program := design.program.behavior
  let ctx : Context := {kernel, pid, owner := process.owner}
  let compile : CompileOperand := fun c => expression c 1024
  let compileBody (ctx : Context) (locals : Locals) (origin : Origin)
      (body : List Behavior.Statement) : Compile ProcessState := do
    let postponed := process.postponed
    let code ← statements compile ctx 1024 body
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
    if guard.isSome then
      errorAt stmt.origin .unsupported "guarded targets require disconnection transactions"
    compileBody ctx [] stmt.origin [stmt]
  | .association _ target actual =>
    let .explicit signals := process.sensitivity
      | errorAt target.origin .invalidCore "missing association sensitivity"
    let inputs ← sensitivity {ctx with owner := actual.owner} signals
    let assign ← assignment compile ctx target .transport [{value := actual.expression}] actual.owner
    return {origin := target.origin, body := [assign, .suspend inputs.eraseDups none none]}

/-- Compile every process in elaboration order, then freeze the shared
attribute registry for initialization and subsequent simulation cycles. -/
def prepareProcesses (kernel : Kernel) : Result (Kernel × Array ProcessState) := do
  let ids := Array.range kernel.design.processes.size
  let (processes, implicitSignals) ← (ids.mapM fun i => compileProcess kernel ⟨i⟩).run #[]
  return ({kernel with implicitSignals}, processes)

end LeanVHDL.Simulation
