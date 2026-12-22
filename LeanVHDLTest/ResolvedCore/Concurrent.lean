/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Elab
import LeanVHDL.ResolvedCore.Semantic.Concurrent.API
import LeanVHDLTest.ResolvedCore.Fixtures

/-!
# Hierarchy elaboration tests

These tests check how generic values, generate statements, configuration rules and port
associations affect the elaborated hierarchy. They also check process sensitivities and
driver counts and verify that the validator rejects damaged hierarchies.
-/

namespace LeanVHDL.ResolvedCore.ConcurrentTests
open VHDLFrontEnd Semantic

/-- Report the failed invariant as a test failure. -/
private def ensure (ok : Bool) (message : String) : IO Unit := unless ok do throw (IO.userError message)

/-- Unwrap a successful analysis or include its diagnostics in the test failure. -/
private def must (value : Result α) : IO α :=
  match value with | .ok value => pure value | .error errors => throw (IO.userError (reprStr errors))

/-- Parse a fixture separately so syntax errors cannot satisfy semantic rejection tests. -/
private def file (source : String) (library : String := "work") : IO SourceFile := do
  match parse .design source with
  | .ok tree => return {name := "concurrent.vhdl",tree,library}
  | .error error => throw (IO.userError (error.format source))

/-- Select a top and require a checked hierarchy for the supplied design. -/
private def elaborate (source : String) (top : Semantic.Concurrent.Top := {entity := "t"}) : IO Semantic.Concurrent.Design := do
  return (← must (Semantic.Concurrent.elaborateFiles [← file source] top)).design

/-- Require elaboration to reject a parsed hierarchy. -/
private def reject (source : String) (top : Semantic.Concurrent.Top := {entity := "t"}) : IO Unit := do
  match Semantic.Concurrent.elaborateFiles [← file source] top with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"unexpectedly accepted: {source}")

/-- Check that a delayed assignment allocates a process and a driver. -/
private def scalar : IO Unit := do
  let design ← elaborate "
    entity t is
      port (a:in bit; q:out bit);
    end;

    architecture rtl of t is begin q <= a after 1 ns; end;"
  ensure (design.processes.size == 1 && design.drivers.size == 1) "concurrent assignment was not elaborated"

/-- Check instance-local generic values, iteration direction and branch selection. -/
private def genericsAndGenerates : IO Semantic.Concurrent.Design := do
  let design ← elaborate "
    entity leaf is
      generic(n : positive := 2);
      port(a : in bit_vector(n-1 downto 0); q : out bit_vector(n-1 downto 0));
    end;

    architecture rtl of leaf is begin q <= a; end;

    entity t is
      generic(n : positive := 3);
    end;

    architecture rtl of t is
      signal input_value, output_value : bit_vector(n-1 downto 0);
    begin
      u : entity work.leaf(rtl) generic map(n) port map(input_value,output_value);
      g : for i in n-1 downto 0 generate
        signal local_value : bit;
      begin local_value <= input_value(i); end generate;
      pick : if n = 3 generate
        signal chosen : bit;
      begin chosen <= '1';
      elsif n = 2 generate
        signal chosen : bit;
      begin chosen <= '0';
      else generate
        signal chosen : bit;
      begin chosen <= '0'; end generate;
      choice : case n generate
        when 3 =>
          signal selected_value : bit;
        begin selected_value <= '1';
        when others =>
          signal selected_value : bit;
        begin selected_value <= '0';
      end generate;
    end;
  "
  ensure ((design.instances.toList.filter (fun i => i.kind == .generate)).length == 5) "generate selection/iteration is incorrect"
  ensure (design.instances.any (·.path.endsWith "g(2)")) "descending generate index was lost"
  ensure (!design.instances.any (·.path.endsWith "g(3)")) "generate created an out-of-range instance"
  let parameters := design.objects.toList.filter (·.class_ == .loopParameter)
  ensure (parameters.map (·.initial) == [some (.number 2),some (.number 1),some (.number 0)]) "generate parameter values are not instance-local"
  return design

/-- Elaboration evaluates the aliased function body and follows the selected
procedure to discover its signal driver. Both target names are overloaded. -/
private def aliasBodies : IO Unit := do
  let design ← elaborate "
    entity t is
    end;

    architecture a of t is
      function count(n : integer) return integer is begin return n + 1; end;
      function count(n : integer) return boolean is begin return false; end;
      alias size is count [natural return natural];
      procedure drive(signal x : out bit) is begin x <= '1'; end;
      procedure drive(signal x : out boolean) is begin x <= true; end;
      alias set_high is drive [bit];
      signal q : bit;
    begin
      g : for i in 1 to size(2) generate begin end generate;
      process begin set_high(q); wait; end process;
    end;"
  ensure ((design.instances.filter (·.kind == .generate)).size == 3)
    "aliased function produced the wrong generate range"
  ensure (design.drivers.size == 1) "aliased procedure lost its driver"

/-- Check block expansion and default architecture selection. -/
private def blocksAndArchitecture : IO Unit := do
  let design ← elaborate "
    entity t is
    end;

    architecture old of t is begin end;

    architecture newest of t is begin
    b : block is generic(n : positive := 2); generic map(3); port(x : in bit; y : out bit); port map('1',open);
      signal v : bit_vector(n-1 downto 0);
    begin y <= x; end block b;
  end;"
  ensure (design.instances.any (·.kind == .block_)) "block was not instantiated"
  let .entity _ architecture := design.instances[0]!.kind | throw (IO.userError "missing root entity")
  ensure ((design.program.behavior.library.names.declarations[architecture.index]!).name.spelling == "newest") "default architecture is not most recently analyzed"

/-- Exercise scalar leaf routing for arrays, records and individual associations. -/
private def compositeMaps : IO Unit := do
  let _ ← elaborate "
    entity leaf is
      port (p : in bit_vector);
    end;

    architecture a of leaf is begin end;

    entity t is
    end;

    architecture a of t is signal x,y : bit; begin u:entity work.leaf port map(p(0)=>x,p(1)=>y); end;"
  let _ ← elaborate "
    entity leaf is
      generic(p : bit_vector(1 downto 0));
    end;

    architecture a of leaf is begin
      g:if p(0) = '1' generate begin end generate;
    end;

    entity t is
    end;

    architecture a of t is begin u:entity work.leaf generic map(p(0)=>'1',p(1)=>'0'); end;"
  let _ ← elaborate "
    entity leaf is
      port (p : out bit_vector(1 downto 0));
    end;

    architecture a of leaf is begin p <= \"10\"; end;

    entity t is
    end;

    architecture a of t is signal x,y : bit; begin u:entity work.leaf port map(p(0)=>x,p(1)=>y); end;"
  let _ ← elaborate "
    entity leaf is
      port (p : in bit_vector(1 downto 0));
    end;

    architecture a of leaf is begin end;

    entity t is
    end;

    architecture a of t is signal x : bit_vector(0 to 1); begin u:entity work.leaf port map(x); end;"
  let _ ← elaborate "
    entity t is
    end;

    architecture a of t is
    function total(n:integer) return integer is variable sum_value:integer:=0;
    begin for i in 1 to n loop sum_value:=sum_value+i; end loop; return sum_value; end;
    begin g:for i in 1 to total(3) generate begin end generate; end;"
  let localTypes ← elaborate "
    entity t is
    end;

    architecture a of t is begin g:for i in 1 to 2 generate
    type state is (idle,active); signal x:state; begin end generate; end;"
  let identities := localTypes.objects.toList.filterMap (fun o => if o.class_ == .signal then some o.subtype.type else none)
  ensure (identities.length == 2 && identities.eraseDups.length == 2) "local type identity was shared across generate instances"

/-- Check component bindings and explicit configuration selection. -/
private def configurations : IO Unit := do
  let cells := "
    entity c is
      port (a:in bit;q:out bit);
    end;

    architecture first of c is begin q<=a;end;

    architecture newest of c is begin q<=not a;end;"
  let root := "

    entity t is
    end;

    architecture a of t is component c is port(a:in bit;q:out bit);end component;signal x,y:bit;"
  let design ← elaborate (cells ++ root ++ "for all:c use entity work.c(first);begin u:c port map(x,y);end;")
  ensure (design.instances.any (fun i => match i.kind with
    | .entity _ architecture => (design.program.behavior.library.names.declarations[architecture.index]!).name.spelling == "first"
    | _ => false)) "configuration specification did not select its architecture"
  let configured ← elaborate (cells ++ root ++ "begin u:c port map(x,y);end;
    configuration selected of t is for a for u:c use entity work.c(first);end for;end for;end configuration;") {entity := "selected"}
  ensure (configured.instances.any (·.configuration.isSome)) "top configuration was not retained"
  let _ ← elaborate (cells ++ "
    configuration selected of c is for first end for;end;

    entity t is
    end;

    architecture a of t is signal x,y:bit;begin u:configuration work.selected port map(x,y);end;")
  let _ ← elaborate "
    entity c is
      generic(n:positive);
      port(a:in bit;q:out bit);
    end;

    architecture a of c is begin q<=a;end;

    entity t is
    end;

    architecture a of t is component other is generic(m:positive:=2);port(d:in bit;o:out bit);end component;
    for all:other use entity work.c(a) generic map(n=>m) port map(a=>d,q=>o);signal x,y:bit;
    begin u:other port map(x,y);end;"
  let ignored ← elaborate (cells ++ root ++ "for all:c use open;begin u:c port map(x,y);end;")
  let some marker := ignored.instances.find? (fun i => i.kind matches .unbound _)
    | throw (IO.userError "USE OPEN lost the unbound statement")
  ensure (marker.objects.isEmpty && marker.scopes.isEmpty && marker.children.isEmpty &&
    ignored.processes.isEmpty) "USE OPEN elaborated a component interface or design entity"
  let absent ← elaborate (root ++ "begin u:c port map(not x,y);v:c port map(x,y);end;")
  ensure (absent.processes.isEmpty && absent.drivers.isEmpty && absent.objects.size == 2)
    "missing default binding created a port, driver or implicit input assignment"
  reject (root ++ "begin u:c port map(42,y);end;")
  reject ("entity c is
    port(a:in bit;q:out bit);
  end;" ++ root ++ "begin u:c port map(x,y);end;")

/-- Keep language-rule regressions independent of GHDL support. -/
private def lrmRegressions : IO Unit := do
  for actual in ["inertial x", "p=>inertial '1'"] do
    let design ← elaborate ("
      entity c is
        port (p:in bit);
      end;

      architecture a of c is begin end;

      entity t is
      end;

      architecture a of t is signal x:bit;begin u:entity work.c port map(" ++ actual ++ ");end;")
    ensure (design.processes.size == 1 && design.connections.isEmpty && design.drivers.size == 1) "explicit inertial actual lost its anonymous signal process"
  let unaffected ← elaborate "
    entity t is
    end;

    architecture a of t is signal q:bit;begin q<=unaffected;q<='1';end;"
  ensure (unaffected.drivers.size == 1) "unaffected assignment created a driver"
  let configuredExample ← must (Concurrent.elaborateFiles Fixtures.lanes {entity := "configured"})
  ensure (configuredExample.design.processes.size == 3 && configuredExample.design.drivers.size == 3) "configured lane example is incomplete"
  let testbench ← must (Concurrent.elaborateFiles Fixtures.bench {entity := "bench"})
  ensure (testbench.design.processes.size == 1 && testbench.design.drivers.size == 1) "testbench hierarchy was not fully elaborated"

/-- Check equivalent-process sensitivity against the signals read by the assignment. -/
private def sensitivity : IO Unit := do
  let design ← elaborate "
    entity t is
      port (a:in bit;q:out bit_vector(0 to 1));
    end;

    architecture a of t is
    signal index_value:integer range 0 to 1 := 0;signal delay_value:time:=1 ns;signal message_value:string(1 to 1):=\"X\";
    begin q(index_value)<=a after delay_value;assert a='0' report message_value;end;"
  let library := design.program.behavior.library
  let names := design.processes.toList.map fun process => match process.sensitivity with
    | .explicit signals => signals.filterMap fun expression => (denotedObject expression).map fun id => (library.names.declarations[id.index]!).name.spelling
    | _ => []
  ensure (names == [["index_value","a"],["a"]]) "equivalent-process sensitivity includes a target, delay, or assertion message"

/-- Reject illegal fixtures during the intended stage of analysis. -/
private def rejections : IO Unit := do
  reject "
    entity t is
    end;

    architecture a of t is signal x : bit; begin x <= '1'; x <= '0'; end;"
  reject "
    entity t is
      port (i : in bit);
    end;

    architecture a of t is begin i <= '1'; end;"
  reject "
    entity t is
    end;

    architecture a of t is begin g : if 1 generate end generate; end;"
  reject "
    entity t is
    end;

    architecture a of t is signal condition_value : boolean; begin g : if condition_value generate end generate; end;"
  reject "
    entity leaf is
      generic(n:positive);
    end;

    architecture a of leaf is begin end;

    entity t is
    end;

    architecture a of t is begin u:entity work.leaf; end;"
  reject "
    entity t is
    end;

    architecture a of t is begin u: entity work.t; end;" {entity := "t"}

/-- A guard belongs to its block instance. Every scalar delay must follow
the specification in that instance, even after generic substitution. -/
private def guardInvariants : IO Unit := do
  let design ← elaborate "
    library ieee; use ieee.std_logic_1164.all;

    entity t is
    end entity;

    architecture rtl of t is
    begin
      gate : block (true)
        signal q : std_logic_vector(1 downto 0) bus;
        disconnect q : std_logic_vector after 1 ns;
      begin
        q <= guarded \"10\";
      end block;
    end architecture;"
  let delays := design.disconnectDelays
  ensure (delays.size == 2 && delays.toList.all (·.2 == 1000000)) "missing scalar delays"
  let instances := design.instances.map fun inst => {inst with guard := none}
  ensure (!(Semantic.Concurrent.validateDesign {design with instances}).isOk) "accepted missing guard"
  ensure (!(Semantic.Concurrent.validateDesign {design with disconnectDelays := {}}).isOk)
    "accepted missing disconnection delays"

/-- Require validation to reject corrupted instance, process and driver tables. -/
private def mutations (design : Semantic.Concurrent.Design) : IO Unit := do
  for broken in [{design with objects := #[]},{design with drivers := #[]},{design with instances := #[]},{design with processes := #[],drivers := #[]}] do
    match Semantic.Concurrent.validateDesign broken with
    | .error _ => pure ()
    | .ok _ => throw (IO.userError "validator accepted corrupted hierarchy")

/-- Test hierarchy elaboration and invariant checking across connected instances. -/
def run : IO Unit := do
  scalar
  let design ← genericsAndGenerates
  aliasBodies
  blocksAndArchitecture
  compositeMaps
  configurations
  lrmRegressions
  sensitivity
  rejections
  mutations design
  guardInvariants
  IO.println "Concurrent tests passed: generic hierarchy, generic specialization, generates, blocks, default architectures, connections, drivers and invariant checks."

end LeanVHDL.ResolvedCore.ConcurrentTests
