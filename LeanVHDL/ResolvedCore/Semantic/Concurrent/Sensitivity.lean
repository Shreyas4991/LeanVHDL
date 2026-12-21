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

/-- A name whose selected leaves can be fixed before simulation begins. -/
def staticName : Nat → Expr → Bool
  | 0, _ => false
  | fuel+1, expression => match expression.term with
    | .reference _ => true
    | .checkSubtype _ value | .field value _ => staticName fuel value
    | .index value indices => staticName fuel value && indices.all (·.staticness != .dynamic)
    | .slice value range => staticName fuel value && range.left.staticness != .dynamic && range.right.staticness != .dynamic
    | _ => false

/-- LRM 10.2: retain the longest static signal names, including selectors of a
non-static name. Function bodies are not an implicit concurrent-call sensitivity. -/
def expressionSignals (library : Library) : Nat → Expr → List Expr
  | 0, _ => []
  | fuel+1, expression =>
    if isImplicitSignal expression then [expression]
    else if signalObject library expression && staticName (fuel+1) expression then [expression]
    else match expression.term with
      | .call _ args => args.flatMap (expressionSignals library fuel)
      | .dereference value | .field value _ | .checkSubtype _ value | .qualify _ value | .convert _ value => expressionSignals library fuel value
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
    | .checkSubtype _ value | .field value _ => targetSelectors library fuel value
    | .index value indices => targetSelectors library fuel value ++ indices.flatMap (expressionSignals library fuel)
    | .slice value range => targetSelectors library fuel value ++ expressionSignals library fuel range.left ++ expressionSignals library fuel range.right
    | .aggregate items => items.flatMap (fun item => targetSelectors library fuel item.value)
    | _ => []

private def inputs (library : Library) : Nat → List Behavior.Statement → List Expr
  | 0, _ => []
  | fuel+1, statements => statements.flatMap fun statement => match statement.node with
    | .assignSignal target _ waveform => targetSelectors library fuel target ++ (match waveform with
      | .unaffected => []
      | .transactions elements => elements.flatMap (fun t => t.value.toList.flatMap (expressionSignals library fuel)))
    | .branch condition yes no => expressionSignals library fuel condition ++ inputs library fuel (yes ++ no)
    | .case_ selector alternatives => expressionSignals library fuel selector ++ inputs library fuel (alternatives.flatMap (·.statements))
    | .assert_ condition _ _ => expressionSignals library fuel condition
    | .call id arguments =>
      match library.bindings[id.index]?.join with
      | some (.callable signature) => (signature.parameters.zip arguments).flatMap fun (formal,actual) =>
        if formal.mode == .in_ || formal.mode == .inout then expressionSignals library fuel actual else []
      | _ => []
    | _ => []

def equivalentSensitivity (library : Library) (statement : Behavior.Statement) (guard : Option DeclId) : Behavior.Sensitivity := Id.run do
  let mut signals := inputs library 1024 [statement]
  if let some id := guard then
    if let some (.object object) := library.bindings[id.index]?.join then
      signals := signals ++ [{type := Builtin.boolean,subtype := some object.subtype,term := .reference id}]
  return .explicit (signals.eraseDups)

def associationSensitivity (library : Library) (expression : Expr) : Behavior.Sensitivity :=
  .explicit ((expressionSignals library 1024 expression).eraseDups)

end LeanVHDL.ResolvedCore.Semantic.Concurrent
