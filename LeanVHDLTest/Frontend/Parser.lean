/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Unexpanders
import LeanVHDLTest.Frontend.Directives

/-!
# Frontend regression tests

The frontend tests cover lexical boundaries, grammar, source reconstruction and the Lean
syntax for embedded VHDL. They check that valid fragments survive a round trip and that
malformed fragments produce diagnostics.

Compile-time examples also test command blocks and pretty printing. `lake exe
frontend_tests` builds the examples and runs the remaining checks.
-/

namespace LeanVHDL.VHDLFrontEnd.Tests
open CST

/-- Fail the suite with a description of the violated frontend invariant. -/
private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Require lossless source reconstruction and a stable parse after reconstruction. -/
private def accepted (fragment : Fragment) (source : String) : IO Tree := do
  match parse fragment source with
  | .error d => throw (IO.userError s!"{d.format source}\n{source}")
  | .ok tree =>
    check (tree.source == source) s!"source reconstruction changed: {source}"
    let .ok again := parse fragment tree.source | throw (IO.userError "reparse failed")
    check (tree == again) "reparse changed the concrete tree"
    return tree

/-- Require a syntax diagnostic for the supplied fragment. -/
private def rejected (fragment : Fragment) (source : String) : IO Unit :=
  check (match parse fragment source with | .error _ => true | .ok _ => false)
    s!"unexpectedly accepted: {source}"

/-- Exercise the syntax used in IEEE and STD package declarations and bodies. -/
private def librarySyntax : IO Unit := do
  for op in ["and", "nand", "or", "nor", "xor", "xnor"] do
    let tree ← accepted .expression s!"{op} (x)"
    check ((tree.find .unaryExpr).length == 1) "missing reduction operator"
  let allocator ← accepted .expression "new string'(\"data\")"
  check ((allocator.find .qualifiedExpr).length == 1) "lost allocator initializer"
  let qualified ← accepted .expression "bit'('1')"
  check ((qualified.find .qualifiedExpr).length == 1) "misread qualification as a character"
  discard (accepted .sequential "return '(';")
  for source in [
      "function \"AND\"(a : bit) return bit is begin return a; end function \"and\";",
      "alias read_bit is read [line, bit];",
      "alias f is g [return boolean];",
      "alias sum is \"+\" [work.p.word, work.p.word return work.p.word];",
      "subtype bus_type is (resolve_bit) bit_vector;",
      "subtype matrix_type is ((resolve_bit)) matrix;"] do
    discard (accepted .declaration source)
  for actual in ["<>", "default", "n => 4"] do
    let tree ← accepted .design s!"package p is generic (
      package instance is new work.template generic map ({actual})); end;"
    check ((tree.find .interfacePackage).length == 1) "missing package interface"
  for source in [
      "function \"+\" return bit is begin return '1'; end function \"-\";",
      "alias f is g [bit,];", "alias f is g [return ];",
      "subtype t is () bit_vector;"] do
    rejected .declaration source
  rejected .expression "new string'("
  rejected .expression "and"
  rejected .design "
    entity t is
      port(package p is new work.template generic map (<>));
    end;"

/-- Multibyte characters count by byte both before and inside the selected text. -/
private def sourceSpans : IO Unit := do
  let tree ← accepted .expression "-- λ\n \"é\" -- end"
  let [literal, eof] := tree.tokens | throw (IO.userError "expected one literal and EOF")
  check (literal.span == ⟨7, 11⟩) "literal span must exclude the leading comment"
  check (tree.span? == some literal.span) "expression span must exclude trailing comments"
  check (eof.span == ⟨18, 18⟩) "EOF must occupy an empty span after trailing text"
  let .ok #[only] := lex "-- comment only" | throw (IO.userError "expected only EOF")
  check (Tree.node .designFile [.token only]).span?.isNone "a tree containing only EOF has no span"

/-- Complete files require a unit. Package declarations and file type
definitions use a narrower grammar than their enclosing declarative part. -/
private def designGrammar : IO Unit := do
  for source in ["", "-- comment only", "/* block */", "`vendor options\n"] do
    rejected .design source
  let body := "function f return integer is begin return 1; end function;"
  rejected .design s!"package pkg is {body} end package;"
  discard (accepted .design s!"package pkg is
  function f return integer;
end package;

package body pkg is
  {body}
end package body;")
  rejected .declaration "type samples is file of real_vector(0 to 3);"
  discard (accepted .design "package files is
  subtype row is real_vector(0 to 3);
  type samples is file of row;
end package;")

/-- The lexer preserves tool lines and distinguishes ISO graphic characters
from line boundaries and extended identifier delimiters. -/
private def lexicalBoundaries : IO Unit := do
  for source in ["10ns", "2#10#ns", "2#10#123", "10\\units\\"] do
    let .error diagnostic := lex source | throw (IO.userError s!"missing separator in {source}")
    check (diagnostic.message.contains "separator") "unexpected separator diagnostic"
  for source in ["10 ns", "10/* gap */ns", "10X\"0\""] do
    discard (accepted .expression source)
  discard (accepted .expression "`vendor option(1)\r\nÉtage + 1")
  discard (accepted .expression "-- discard\rÉtage + 1")
  discard (accepted .expression "`\\tool name\\ text\n'ÿ'")
  discard (accepted .expression "\"`protect\"")
  for source in ["\\\\", "\\bad\tname\\", "'λ'", "a × b", "a ÷ b", "` \n1", "`1bad\n1"] do
    rejected .expression source
  let .error diagnostic := lex "  `PrOtEcT begin_protected\nabc"
    | throw (IO.userError "protected text was silently accepted")
  check (diagnostic.offset == 2 && diagnostic.message.contains "PROTECT")
    "missing PROTECT diagnostic at the directive"

/-- Check parsing, lossless reconstruction and malformed input diagnostics. -/
def unitTests : IO Unit := do
  DirectiveTests.run
  designGrammar
  sourceSpans
  lexicalBoundaries
  librarySyntax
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
      "with S select Q <= guarded transport A after 1 ns when 0, B when others;",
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
  rejected .design "
    entity x is
      port (a : in bit;);
    end entity;"
  rejected .concurrent "Q <= A after;"
  rejected .concurrent "with S select Q <= transport guarded A when others;"
  rejected .sequential "with S select Q <= guarded A when others;"
  rejected .sequential "Q <= guarded A;"
  rejected .concurrent "process disconnect all : bit after 0 ns; begin wait; end process;"
  discard (accepted .declaration "disconnect q(0), q(2) : level after 4 ns;")
  rejected .concurrent "p: process(all) begin Q <= A;"
  for source in ["\"unterminated", "\\unterminated", "x__y", "x_", "1e+"] do
    check (match lex source with | .error _ => true | .ok _ => false)
      s!"lexer unexpectedly accepted {source}"

/-- Syntax construction checks: quotations elaborate to closed constructor data. -/
def quotedExpression : Tree := [vhdl_expr| A + B |]
#guard quotedExpression.source == " A + B "

def quotedComments : Tree := [vhdl|
-- Keep this leading comment.
ENTITY sample IS
END ENTITY sample; -- and this trailing comment
|]
#guard quotedComments.source.startsWith "\n-- Keep this leading comment."

def quotedStringTerminator : Tree := [vhdl_seq| report "|]"; |]
def quotedCommentTerminator : Tree := [vhdl_seq| null; -- |] inside comment
|]
/-- A closing marker embedded in a delimited comment remains part of the source. -/
def quotedBlockTerminator : Tree := [vhdl_seq| /* |] */ null; |]

/-- Vendor directive data belongs to its line, including apparent Lean syntax. -/
def directiveTerminator : Tree := [vhdl_seq| `vendor |]
  null; |]

#guard quotedBlockTerminator.source.contains "/* |] */"
#guard directiveTerminator.source.contains "`vendor |]"
#guard quotedStringTerminator.source == " report \"|]\"; "

/-- Command blocks preserve VHDL lexical boundaries and generate named definitions. -/
vhdl commandExample where
-- end vhdl in a comment does not close the command.
/*
end vhdl
*/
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
  ENTITY another IS
  END ENTITY another;
  end vhdl
#guard (indentedExample.find .entityDecl).length == 1

open Lean Elab Command in
run_cmd do
  let design := "entity e is
end entity e;"
  let missing := "vhdl missing where\n" ++ design
  let invalid := "vhdl invalid where" ++ design ++ "\nend vhdl"
  match Parser.runParserCategory (← getEnv) `command invalid with
  | .ok _ => throwError "accepted 'where' without a lexical boundary"
  | .error _ => pure ()
  for source in [missing, missing ++ "\nend vhdl_name",
      "vhdl missing where
        entity vhdl is
        end vhdl;
        -- end vhdl"] do
    match Parser.runParserCategory (← getEnv) `command source with
    | .ok _ => throwError "accepted a command block without its terminator"
    | .error message =>
      unless (message.splitOn "expected 'end vhdl'").length > 1 do
        throwError "missing the block-termination diagnostic: {message}"

open Lean Elab Command Term Meta PrettyPrinter in
run_cmd liftTermElabM do
  for (fragment, source) in [
      (Fragment.expression, " A + B * C "),
      (.design, "-- " ++ String.ofList (List.replicate 4100 'é') ++ "
        entity e is
        end;"),
      (.declaration, " signal x : bit; "),
      (.sequential, " report \"|]\"; "),
      (.concurrent, " Q <= not A after 20 ps; "),
      (.design, "-- retained
        ENTITY e IS
        END ENTITY e;\n")] do
    let e ← elaborateSource fragment source
    let prettySyntax ← PrettyPrinter.delab e
    let rendered := (← PrettyPrinter.ppTerm prettySyntax).pretty
    unless rendered.startsWith "[vhdl" || rendered.startsWith "vhdl" do
      throwError "CST was not unexpanded into VHDL syntax: {rendered}"
    let .ok reparsed := Parser.runParserCategory (← getEnv) `term rendered
      | throwError "unexpander produced invalid Lean syntax: {rendered}"
    let e' ← elabTerm reparsed none
    unless ← isDefEq e e' do
      throwError "unexpansion changed the CST: {rendered}"

/-- Run the frontend suite and report success to the invoking driver. -/
def run : IO Unit := do
  unitTests
  IO.println "Frontend, quotations, and unexpansion tests passed."

end LeanVHDL.VHDLFrontEnd.Tests
