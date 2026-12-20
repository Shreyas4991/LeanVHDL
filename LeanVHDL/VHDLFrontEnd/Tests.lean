/-
Copyright (c) 2026 CircleanN Authors.
Authors: CircleanN Authors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd

/-!
Run with `lake exe frontend_tests` from the LeanVHDL root.
-/

namespace LeanVHDL.VHDLFrontEnd.Tests
open CST

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def accepted (fragment : Fragment) (source : String) : IO Tree := do
  match parse fragment source with
  | .error d => throw (IO.userError s!"{d.format source}\n{source}")
  | .ok tree =>
    check (tree.source == source) s!"source reconstruction changed: {source}"
    let .ok again := parse fragment tree.source | throw (IO.userError "reparse failed")
    check (tree == again) "reparse changed the concrete tree"
    return tree

private def rejected (fragment : Fragment) (source : String) : IO Unit :=
  check (match parse fragment source with | .error _ => true | .ok _ => false)
    s!"unexpectedly accepted: {source}"

def unitTests : IO Unit := do
  for source in [
      "a + b * c", "(a + b) * c", "A'event and A = '1'",
      "rising_edge(CLK)", "vector(7 downto 0)", "work.pkg.value",
      "16#A.F#E+2", "8X\"Af\"", "B\"1010_0110\"", "2.5 ns",
      "(others => '0')", "(0 | 1 => '1', others => '0')",
      "std_logic_vector'(\"0101\")", "\\Mixed Case\\", "'('", "'-'",
      "\"text with \"\"quotes\"\"\"", "-- λ comment\n A + B -- final comment\n"] do
    discard (accepted .expression source)
  let precedence ← accepted .expression "a + b * c"
  let outer := (precedence.find .binaryExpr).head!
  check ((outer.find .binaryExpr).length == 2) "operator precedence was lost"
  for source in [
      "Q <= transport A after 20 ps, B after 40 ps;",
      "Q <= reject 5 ps inertial A after 20 ps;",
      "Q <= A when E = '1' else B;",
      "u: entity work.cell(rtl) generic map (N => 3) port map (D => A, Q => open);",
      "p: process(all) begin if E then Q <= D; else Q <= '0'; end if; end process p;",
      "g: for I in 3 downto 0 generate Q(I) <= D(I); end generate g;",
      "g: if E generate Q <= D; else generate Q <= '0'; end generate g;",
      "with S select Q <= A when 0, B when others;",
      "assert A = B report \"mismatch\" severity error;"] do
    discard (accepted .concurrent source)
  for source in [
      "wait on A, B until E for 20 ns;", "report \"a\"\"b\" severity note;",
      "for I in 0 to N loop Q(I) <= D(I); end loop;",
      "case S is when 0 | 1 => null; when others => return; end case;",
      "Q <= force out '0';", "Q <= release out;", "V := V + 1;"] do
    discard (accepted .sequential source)
  for source in [
      "signal a, b : std_logic_vector(7 downto 0) := (others => '0');",
      "type state is (idle, running);", "type vec is array (natural range <>) of bit;",
      "type rec is record x : bit; y : integer; end record;",
      "subtype index is integer range 0 to 7;",
      "function f(x : integer) return integer is begin return x + 1; end function f;",
      "type duration is range 0 to 1000 units tick; ns = 10 tick; end units;"] do
    discard (accepted .declaration source)
  discard (accepted .design "CONTEXT ctx IS LIBRARY ieee; USE ieee.std_logic_1164.all; END CONTEXT ctx;")
  discard (accepted .design "package p is constant N : integer := 4; end package p;")
  for source in ["a +", "a garbage", "(a", "f(a,)", "a;", ""] do
    rejected .expression source
  for source in ["signal a : bit", "signal a : bit;;", "signal a, : bit;"] do
    rejected .declaration source
  rejected .design "entity x is port (a : in bit;); end entity;"
  rejected .concurrent "Q <= A after;"
  rejected .concurrent "p: process(all) begin Q <= A;"
  for source in ["\"unterminated", "\\unterminated", "x__y", "x_", "1e+"] do
    check (match lex source with | .error _ => true | .ok _ => false)
      s!"lexer unexpectedly accepted {source}"

/-- Syntax construction checks: quotations elaborate to closed constructor data. -/
def quotedExpression : Tree := [vhdl_expr| A + B |]
#guard quotedExpression.source == " A + B "

def quotedComments : Tree := [vhdl|
-- Keep this leading comment.
ENTITY sample IS END ENTITY sample; -- and this trailing comment
|]
#guard quotedComments.source.startsWith "\n-- Keep this leading comment."

def quotedStringTerminator : Tree := [vhdl_seq| report "|]"; |]
def quotedCommentTerminator : Tree := [vhdl_seq| null; -- |] inside comment
|]
#guard quotedStringTerminator.source == " report \"|]\"; "

/-- Command blocks preserve VHDL lexical boundaries and generate named definitions. -/
vhdl commandExample where
-- end vhdl in a comment does not close the command.
entity vhdl is
end vhdl;

architecture rtl of vhdl is
  signal \end vhdl\ : bit;
begin
  p: process
  begin
    report "end vhdl and |]";
    report "doubled ""end vhdl"" quotes";
    wait;
  end process;
end architecture rtl;
end vhdl -- This comment belongs to Lean.

def afterCommand : Nat := 42
#guard afterCommand == 42
#guard (commandExample.find .entityDecl).length == 1
#guard (commandExample.find .architectureBody).length == 1
#guard (commandExample.find .reportStmt).length == 2
#guard commandExample.source.startsWith "\n-- end vhdl in a comment"
#guard (commandExample.source.splitOn "This comment belongs to Lean.").length == 1

vhdl indentedExample where
  ENTITY another IS END ENTITY another;
  end vhdl
#guard (indentedExample.find .entityDecl).length == 1

open Lean Elab Command in
run_cmd do
  match Parser.runParserCategory (← getEnv) `command
      "vhdl invalid whereentity e is end entity e;\nend vhdl" with
  | .ok _ => throwError "accepted 'where' without a lexical boundary"
  | .error _ => pure ()
  for source in [
      "vhdl missing where\nentity e is end entity e;",
      "vhdl missing where\nentity e is end entity e;\nend vhdl_name",
      "vhdl missing where\nentity vhdl is end vhdl;\n-- end vhdl"] do
    match Parser.runParserCategory (← getEnv) `command source with
    | .ok _ => throwError "accepted a command block without its terminator"
    | .error message =>
      unless (message.splitOn "expected 'end vhdl'").length > 1 do
        throwError "missing the block-termination diagnostic: {message}"

open Lean Elab Command Term Meta PrettyPrinter in
run_cmd liftTermElabM do
  for (fragment, source) in [
      (Fragment.expression, " A + B * C "),
      (.declaration, " signal x : bit; "),
      (.sequential, " report \"|]\"; "),
      (.concurrent, " Q <= not A after 20 ps; "),
      (.design, "-- retained\nENTITY e IS END ENTITY e;\n")] do
    let .ok tree := parse fragment source | throwError "test input did not parse"
    let e := toExpr tree
    let prettySyntax ← PrettyPrinter.delab e
    let rendered := (← PrettyPrinter.ppTerm prettySyntax).pretty
    unless rendered.startsWith "[vhdl" || rendered.startsWith "vhdl" do
      throwError "CST was not unexpanded into VHDL syntax: {rendered}"
    let .ok reparsed := Parser.runParserCategory (← getEnv) `term rendered
      | throwError "unexpander produced invalid Lean syntax: {rendered}"
    let e' ← elabTerm reparsed none
    unless ← isDefEq e e' do
      throwError "unexpansion changed the CST: {rendered}"

end LeanVHDL.VHDLFrontEnd.Tests

def main : IO Unit := do
  LeanVHDL.VHDLFrontEnd.Tests.unitTests
  IO.println "Frontend, quotations, and unexpansion tests passed."
