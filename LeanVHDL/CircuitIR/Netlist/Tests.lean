/-
Copyright (c) 2026 CircleanN Authors.
Authors: CircleanN Authors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd
import LeanVHDL.CircuitIR.Netlist.Generate
import LeanVHDL.CircuitIR.Netlist.Circuit

/-! Regression tests for extraction, names, aliases, and unsupported behavior. -/
namespace LeanVHDL.CircuitIR.Netlist.Tests
open ResolvedCore

private def ensure (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def must (result : Result α) : IO α :=
  match result with
  | .ok value => pure value
  | .error errors => throw (IO.userError (reprStr errors))

def compile (text : String) (top : String := "t") : IO Checked := do
  let tree ← match VHDLFrontEnd.parse .design text with
    | .ok tree => pure tree
    | .error e => throw (IO.userError (e.format text))
  let checked ← must (Semantic.Concurrent.elaborateFiles
    [{name := "rtl.vhdl",tree}] {entity := top})
  must (generate checked)

private def reject (text reason : String) : IO Unit := do
  let tree ← match VHDLFrontEnd.parse .design text with
    | .ok tree => pure tree
    | .error e => throw (IO.userError (e.format text))
  let checked ← must (Semantic.Concurrent.elaborateFiles
    [{name := "rejected.vhdl",tree}] {entity := "t"})
  match generate checked with
  | .error errors =>
    ensure (errors.any (fun e => (e.message.splitOn reason).length > 1))
      s!"wrong diagnostic for {reason}: {reprStr errors}"
  | .ok _ => throw (IO.userError s!"accepted unsupported {reason}")

private def connections : IO Unit := do
  let p := (← compile "entity odd_name is port(A:in bit;Q:out bit);end;
    architecture impl of odd_name is begin Q<=not A;end;
    entity t is port(a,b:in bit;q:out bit);end;
    architecture rtl of t is signal x:bit;begin
      u:entity work.odd_name(impl) port map(Q=>x,A=>b); q<=x nand a;end;").program
  for a in [false,true] do
    for b in [false,true] do
      let values := p.eval (fun i => if i.val == 0 then a else b)
      ensure ((List.finRange p.outputs.size).all (fun i => values i == !(!b && a)))
        "named/reordered hierarchy port maps changed logic"
  let p := (← compile "entity t is port(a:in bit_vector(1 downto 0);
    q:out bit_vector(1 downto 0));end;
    architecture rtl of t is begin q(0)<=not a(1);q(1)<=a(0);end;").program
  for a in [false,true] do
    for b in [false,true] do
      let values := p.eval (fun i => if i.val == 0 then a else b)
      ensure ((List.finRange p.outputs.size).all
        (fun i => values i == (if i.val == 0 then b else !a)))
        "array ordinal routing changed VHDL index order"
  let p := (← compile "entity t is generic(N:positive:=3);port(q:out boolean);end;
    architecture rtl of t is begin q <= (N = 3);end;").program
  ensure ((List.finRange p.outputs.size).all (fun i => p.eval (fun _ => false) i))
    "generic constant expression was not specialized"
  let p := (← compile "entity t is port(a,b:in bit;sel:in boolean;q:out bit);end;
    architecture rtl of t is begin process(all) begin
      if sel then q<=a;else q<=b;end if;end process;end;").program
  for a in [false,true] do
    for b in [false,true] do
      for sel in [false,true] do
        let values := p.eval (fun i => if i.val == 0 then a else if i.val == 1 then b else sel)
        ensure ((List.finRange p.outputs.size).all (fun i => values i == (if sel then a else b)))
          "conditional process changed mux logic"

private def unsupported : IO Unit := do
  reject "entity t is port(a,en:in bit;q:out bit);end;architecture rtl of t is begin
    process(a,en) begin if en='1' then q<=a;end if;end process;end;" "process must"
  reject "entity t is port(a,b:in bit;q:out bit);end;architecture rtl of t is begin
    process(a) begin q<=a and b;end process;end;" "sensitivity"
  reject "entity t is port(q:out bit);end;architecture rtl of t is begin
    q<=not q after 1 ns;end;" "cycle"
  reject "library ieee;use ieee.std_logic_1164.all;entity t is port(q:out std_logic);end;
    architecture rtl of t is begin q<='0';q<='1';end;" "multiple drivers"
  reject "library ieee;use ieee.std_logic_1164.all;entity t is port(q:out std_logic);end;
    architecture rtl of t is begin q<='X';end;" "two-state"
  reject "entity t is port(q:out bit);end;architecture rtl of t is begin
    process begin q<='1';wait for 1 ns;end process;end;" "process must"
  reject "entity t is port(q:out bit);end;architecture rtl of t is begin
    q<='0', '1' after 1 ns;end;" "unsupported process"
  reject "entity t is port(a:in bit;q:out bit);end;architecture rtl of t is
    subtype only_high is bit range '1' to '1';begin q<=only_high'(a);end;" "subtype"
  reject "entity t is port(a:in bit;q:out bit);end;architecture rtl of t is begin
    process(a) variable remembered:bit;begin q<=a;end process;end;" "stateful object"

def run : IO Unit := do
  let p := (← compile "entity t is port(a,b:in bit;q:out bit);end;
    architecture rtl of t is signal x:bit;begin x<=a and b;q<=not x;end;").program
  ensure (p.gates.length == 2) "Boolean equations did not become two gates"
  for a in [false,true] do
    for b in [false,true] do
      let values := p.eval (fun i => if i.val == 0 then a else b)
      ensure ((List.finRange p.outputs.size).all (fun i => values i == !(a && b)))
        "generated reconvergent logic has the wrong value"
  connections
  unsupported
  IO.println "Netlist tests passed: generated arrows, alias routing, hierarchy, arrays, \
    generics, muxes, and explicit rejection cases."

end LeanVHDL.CircuitIR.Netlist.Tests

def main (args : List String) : IO Unit := do
  if args.isEmpty then LeanVHDL.CircuitIR.Netlist.Tests.run
  else if args[0]? == some "--eval" && args.length == 4 then
    let text ← IO.FS.readFile args[3]!
    let checked ← LeanVHDL.CircuitIR.Netlist.Tests.compile text args[1]!
    let p := checked.program
    let bits := args[2]!.toList.toArray
    unless bits.size == p.inputs.size && bits.all (fun b => b == '0' || b == '1') do
      throw (IO.userError "input bit string has wrong width or alphabet")
    let output := p.eval (fun i => bits[i]! == '1')
    IO.println (String.ofList ((List.finRange p.outputs.size).map
      (fun i => if output i then '1' else '0')))
  else throw (IO.userError "usage: netlist_tests [--eval TOP BITS SOURCE.vhdl]")
