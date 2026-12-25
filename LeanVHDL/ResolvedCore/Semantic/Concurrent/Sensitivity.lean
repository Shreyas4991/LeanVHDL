/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Concurrent.Model

/-!
# Sensitivity of implicit processes

This module determines which signal changes can wake the processes that represent concurrent
statements and port expressions. It collects the relevant signal reads from typed
expressions and removes duplicate entries.

For example, the index in an assignment target contributes to sensitivity, while a signal
read only in a transaction delay does not.
-/

namespace LeanVHDL.ResolvedCore.Semantic.Concurrent

private def signalObject (library : Library) (expression : Expr) : Bool :=
  (denotedObject expression).any fun id =>
    let entry : Option Binding := library.bindings[id.index]?.join
    match entry with
    | some (.object object) => object.class_ == .signal || object.parameterClass == some .signal
    | _ => false

/-- Retain the public name for clients of the concurrent analyzer. -/
abbrev staticName := Semantic.staticName

/-- LRM 10.2: retain the longest static signal names, including selectors of a
non-static name. Function bodies are not an implicit concurrent-call sensitivity. -/
def expressionSignals (library : Library) : Nat → Expr → List Expr
  | 0, _ => []
  | fuel+1, expression =>
    if isImplicitSignal expression then [expression]
    else if signalObject library expression && staticName (fuel+1) expression then [expression]
    else match expression.term with
      | .call _ args => args.flatMap (expressionSignals library fuel)
      | .dereference value | .field value _ | .arrayView _ value | .checkSubtype _ value | .qualify _ value | .convert _ value => expressionSignals library fuel value
      | .index value indices => expressionSignals library fuel value ++ indices.flatMap (expressionSignals library fuel)
      | .slice value range => expressionSignals library fuel value ++ expressionSignals library fuel range.left ++ expressionSignals library fuel range.right
      | .aggregate items => items.flatMap (fun item => expressionSignals library fuel item.value)
      | .attribute_ (.subtype _) _ args => args.flatMap (expressionSignals library fuel)
      | .attribute_ (.value value) _ args =>
        if expression.staticness != .dynamic then [] else expressionSignals library fuel value ++ args.flatMap (expressionSignals library fuel)
      | _ => []

private def targetSelectors (library : Library) : Nat → Expr → List Expr
  | 0, _ => []
  | fuel+1, expression => match expression.term with
    | .arrayView _ value | .checkSubtype _ value | .field value _ => targetSelectors library fuel value
    | .index value indices => targetSelectors library fuel value ++ indices.flatMap (expressionSignals library fuel)
    | .slice value range => targetSelectors library fuel value ++ expressionSignals library fuel range.left ++ expressionSignals library fuel range.right
    | .aggregate items => items.flatMap (fun item => targetSelectors library fuel item.value)
    | _ => []

private def inputs (library : Library) (explicitAll : Bool) : Nat → List Behavior.Statement → List Expr
  | 0, _ => []
  | fuel+1, statements => statements.flatMap fun statement => match statement.node with
    | .assignSignal target mode waveform =>
      let reject := match mode with | .inertial time => time.toList | _ => []
      targetSelectors library fuel target ++
      (if explicitAll then reject.flatMap (expressionSignals library fuel) else []) ++
      (match waveform with
      | .unaffected => []
      | .transactions elements => elements.flatMap (fun t =>
        (t.value.toList ++ (if explicitAll then t.after.toList else [])).flatMap
          (expressionSignals library fuel)))
    | .branch condition yes no => expressionSignals library fuel condition ++ inputs library explicitAll fuel (yes ++ no)
    | .case_ _ selector alternatives => expressionSignals library fuel selector ++ inputs library explicitAll fuel (alternatives.flatMap (·.statements))
    | .assert_ condition message severity =>
      let extra := if explicitAll then message.toList ++ severity.toList else []
      (condition :: extra).flatMap (expressionSignals library fuel)
    | .release target _ => targetSelectors library fuel target
    | .assignVariable target value | .force target _ value =>
      targetSelectors library fuel target ++ expressionSignals library fuel value
    | .report message severity => (message :: severity.toList).flatMap (expressionSignals library fuel)
    | .return_ value | .exit_ _ value | .next_ _ value =>
      value.toList.flatMap (expressionSignals library fuel)
    | .loop_ _ scheme body =>
      let bounds := match scheme with
        | .while_ test => [test]
        | .for_ _ range => [range.left, range.right]
        | .forever => []
      bounds.flatMap (expressionSignals library fuel) ++ inputs library explicitAll fuel body
    | .call id arguments =>
      match library.bindings[id.index]?.join with
      | some (.callable signature) => (signature.parameters.zip arguments).flatMap fun (formal,actual) =>
        if formal.mode == .in_ || formal.mode == .inout then expressionSignals library fuel actual else []
      | _ => []
    | _ => []

/-- Find the design unit enclosing a process or subprogram. Source file
identity alone would conflate package bodies and clients in the same file. -/
private def enclosingUnit (library : Library) (scope : ScopeId) : Option DeclId := Id.run do
  let mut current := some scope
  for _ in [:library.names.scopes.size] do
    let some id := current | break
    if let some unit := library.index.units.find? (·.scope == id) then return some unit.declaration
    current := library.names.scopes[id.index]?.bind (·.parent)
  return none

/-- §11.3 extends process(all) through called bodies. Signal parameters
are already represented by their actuals. Nonlocal signal reads from a
different design unit are illegal, even when both units share a file. -/
def allSensitivity (program : Behavior.Program) (scope : ScopeId)
    (statements : List Behavior.Statement) : Result (List Expr) := do
  let library := program.library
  let mut signals := inputs library true 1024 statements
  let unit := enclosingUnit library scope
  for body in Behavior.calledBodies program (Behavior.statementReferences 1024 statements) do
    let initial := (Behavior.initializers library body).flatMap (expressionSignals library 1024)
    for signal in initial ++ inputs library true 1024 body.statements do
      let formal := (denotedObject signal).any fun id =>
        library.names.declarations[id.index]?.any (·.kind == .parameter)
      if formal then continue
      if enclosingUnit library body.scope != unit then
        errorAt signal.origin .typeMismatch "process(all) reads a nonformal signal in another design unit"
      signals := signal :: signals
  return signals.eraseDups

/-- Sensitivity of the implicit process for a concurrent statement. -/
def equivalentSensitivity (library : Library) (statement : Behavior.Statement) (guard : Option DeclId) : Behavior.Sensitivity := Id.run do
  let mut signals := inputs library false 1024 [statement]
  if let some id := guard then
    if let some (.object object) := library.bindings[id.index]?.join then
      signals := signals ++ [{type := Builtin.boolean,subtype := some object.subtype,term := .reference id}]
  return .explicit (signals.eraseDups)

def associationSensitivity (library : Library) (expression : Expr) : Behavior.Sensitivity :=
  .explicit ((expressionSignals library 1024 expression).eraseDups)

end LeanVHDL.ResolvedCore.Semantic.Concurrent
