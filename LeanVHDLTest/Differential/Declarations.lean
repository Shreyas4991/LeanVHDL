/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Ghdl
import LeanVHDL.ResolvedCore.Semantic.Analyze

/-!
# Comparing declaration analysis

These fixtures exercise numeric categories, array bounds, nominal types and access
types in a process declarative region. Both analyzers check each design independently.
-/

namespace LeanVHDLTest.Differential.Declarations

/-- Place local declarations in a process with a symbolic generic bound. -/
private def declaration (label : String) (expected : Expectation) (decls : String) : Fixture :=
  {label, expected, source :=
    "
    entity t is
      generic(n : positive := 4);
    end;

    architecture a of t is " ++
    "begin stimulus : process " ++ decls ++ " begin wait; end process; end;"}

/-- Positive and negative fixtures in stable reporting order. -/
private def cases : List Fixture := [
  declaration "array alias base type" .reject
    "variable x : bit_vector(0 to 1); alias y : string(1 to 2) is x;",
  declaration "real literal" .accept "constant x : real := 0.1 + 0.2;",
  declaration "integer literal in real context" .reject "constant x : real := 1;",
  declaration "mixed literal categories" .reject "constant x : real := 1.0 + 1;",
  declaration "mixed comparison" .reject "constant x : boolean := 1 < 2.0;",
  declaration "explicit numeric conversion" .accept "constant x : real := real(1);",
  declaration "real power" .accept "constant x : real := 2.0 ** 3;",
  declaration "base subtype arithmetic" .accept
    "type small is range 0 to 7; constant x : small := 6 + 6 - 6;",
  declaration "constant inferred bounds" .accept "constant x : bit_vector := X\"A5\";",
  declaration "variable needs bounds" .reject "variable x : bit_vector := \"10\";",
  declaration "array length mismatch" .reject "constant x : bit_vector(3 downto 0) := \"101\";",
  declaration "symbolic bounds" .accept
    "type v is array(natural range <>) of bit; variable x : v(n-1 downto 0);",
  declaration "nominal enumeration mismatch" .reject
    "type a is (x,y); type b is (x,y); constant c : a := b'(x);",
  declaration "access recursion" .accept
    "type node; type link is access node; type node is record tail : link; end record; \
      variable p : link := null;",
  declaration "file record element" .reject
    "type f is file of integer; type r is record bad : f; end record;",
  declaration "overloaded aliases" .accept
    "procedure p(x : integer) is begin null; end; \
     procedure p(x : bit) is begin null; end; \
     alias a is p [natural]; alias a is p [bit];",
  declaration "alias result type" .accept
    "alias flip is \"not\" [bit return bit]; constant b : bit := flip('0');",
  declaration "alias of overloaded literal" .accept
    "type a is (x,y); type b is (y,x); alias z is x [return b]; constant c : b := z;",
  declaration "alias without function result" .reject
    "alias flip is \"not\" [bit];",
  declaration "repeated alias of one procedure" .accept
    "procedure p(x : integer) is begin null; end; \
     alias a is p [integer]; alias a is p [natural]; alias p is p [integer];",
  declaration "alias profile conflict" .reject
    "procedure p(x : integer) is begin null; end; \
     procedure q(x : integer) is begin null; end; \
     alias a is p [natural]; alias a is q [integer];",
  declaration "unopened file" .accept "type f is file of character; file log : f;",
  declaration "descending attribute" .accept
    "subtype backwards is integer range 7 downto 0; constant x : integer := \
      backwards'leftof(3);"
]

/-- Compare LeanVHDL and GHDL on every fixture in this suite. -/
def run : IO Unit :=
  checkAnalysis "Declarations" cases LeanVHDL.ResolvedCore.Semantic.analyzeFiles

end LeanVHDLTest.Differential.Declarations
