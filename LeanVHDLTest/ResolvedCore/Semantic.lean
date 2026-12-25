/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.ResolvedCore.Semantic.Analyze
import LeanVHDLTest.ResolvedCore.Fixtures

/-!
# Type and expression analysis tests

The semantic examples exercise nominal type identity, subtype bounds, overloaded calls and
evaluation of static expressions. Tests query declarations in a known scope and check both
successful results and the diagnostics for invalid expressions.
-/

namespace LeanVHDL.ResolvedCore.SemanticTests
open VHDLFrontEnd

/-- Report the failed invariant as a test failure. -/
private def ensure (value : Bool) (message : String) : IO Unit :=
  unless value do throw (IO.userError message)

/-- Unwrap a successful analysis or include its diagnostics in the test failure. -/
private def must (result : Result α) : IO α :=
  match result with | .ok value => pure value | .error errors => throw (IO.userError (reprStr errors))

/-- Require the expected diagnostic even when several errors are reported. -/
private def expectError (code : ErrorCode) (result : Result α) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"expected failure {repr code}")
  | .error errors => ensure (errors.any (·.code == code)) s!"expected {repr code}, got {repr errors}"

/-- Parse a fixture separately so syntax errors cannot satisfy semantic rejection tests. -/
private def file (text : String) (library : String := "work") : IO SourceFile := do
  match parse .design text with
  | .ok tree => return {name := "semantic-fixture.vhdl", tree, library}
  | .error error => throw (IO.userError (error.format text))

/-- Place the fixture in an architecture with a known declaration context. -/
private def design (declarations : String) : String :=
  s!"library ieee; use ieee.std_logic_1164.all;

entity t is
  generic(n : positive := 4);
end;

architecture a of t is
  {declarations}
begin
end;"

/-- Analyze declarations in the shared test architecture. -/
private def analyze (declarations : String) : IO Semantic.Library := do
  must (Semantic.analyzeFiles [← file (design declarations)])

/-- Find the architecture scope for expression queries. -/
private def arch (library : Semantic.Library) : IO ScopeId :=
  match library.index.units.find? (·.kind == .architecture) with
  | some unit => pure unit.scope | none => throw (IO.userError "missing architecture")

/-- Look up a fixture declaration at the end of the architecture scope. -/
private def find (library : Semantic.Library) (name : String) : IO DeclId := do
  let scope ← arch library
  must (library.names.lookupOne (library.names.point scope) (.identifier (.basic name)))

/-- Read the declared subtype of either a type name or an object. -/
private def subtypeOf (library : Semantic.Library) (name : String) : IO SubtypeId := do
  let id ← find library name
  match library.bindings[id.index]! with
  | some (.subtype sid) => pure sid | some (.object object) => pure object.subtype
  | _ => throw (IO.userError s!"{name} has no subtype")

/-- Resolve an expression and keep any inferred subtype declarations. -/
private def expression (library : Semantic.Library) (text : String) (expected : Option SubtypeId := none) : IO (Semantic.Expr × Semantic.Library) := do
  let scope ← arch library
  match parse .expression text with
  | .ok tree => match Semantic.analyzeExpression library (library.names.point scope) tree expected with
    | .ok result => pure result
    | .error errors => throw (IO.userError s!"expression {text}: {repr errors}")
  | .error error => throw (IO.userError (error.format text))

/-- Check that a syntactically valid expression fails with the specified diagnostic. -/
private def badExpression (library : Semantic.Library) (text : String) (code : ErrorCode)
    (expected : Option SubtypeId := none) : IO Unit := do
  let scope ← arch library
  let .ok tree := parse .expression text | throw (IO.userError s!"invalid test expression {text}")
  expectError code (Semantic.analyzeExpression library (library.names.point scope) tree expected)

/-- Retrieve the static value of a declaration initializer when available. -/
private def constant (library : Semantic.Library) (name : String) : IO (Option Semantic.Value) := do
  let id ← find library name
  let some (.object object) := library.bindings[id.index]! | throw (IO.userError "constant binding missing")
  return object.initial.bind (Semantic.staticValue library)

/-- Exercise nominal user types, composite selection, attributes and overloads. -/
private def userTypes : IO Semantic.Library := do
  let library ← analyze "
    type color is (red, green, blue);
    type other_color is (red, green, blue);
    type small is range -2 to 7;
    subtype count is integer range 0 to n-1;
    subtype tiny is small range 0 to 3;
    type bits is array(natural range <>) of bit;
    subtype nibble is bits(3 downto 0);
    type packet is record state : color; data : nibble; end record;
    type link is access packet;
    type log_file is file of character;
    type duration is range 0 to 100000 units tick; double_tick = 2 tick; end units;
    constant c : color := green;
    constant other : other_color := green;
    constant k : tiny := 2;
    constant v : nibble := \"1010\";
    constant p : packet := (state => red, data => \"1100\");
    constant delay : duration := 3 double_tick;
    constant limit : integer := n-1;
    procedure inspect is
      variable pointer : link := null;
    begin
      null;
    end procedure;
    file log : log_file;
    signal sample : std_logic;
    function f(x : color) return color;
    function f(x : integer; extra : integer := 1) return integer;
  "
  let color ← subtypeOf library "color"
  let other ← subtypeOf library "other_color"
  ensure (library.subtypes[color.index]!.base != library.subtypes[other.index]!.base) "structurally equal enumeration types lost nominal identity"
  ensure ((← constant library "c") == some (.enumeration 1)) "enumeration initializer not resolved"
  ensure ((← constant library "k") == some (.number 2)) "constrained numeric initializer lost value"
  ensure ((← constant library "v") == some (.array [.enumeration 1, .enumeration 0, .enumeration 1, .enumeration 0])) "array string literal is not element typed"
  ensure ((← constant library "delay") == some (.number 6)) "physical units did not normalize to the primary unit"
  ensure ((← constant library "limit")).isNone "generic default was substituted into a generic-dependent expression"
  let limit ← find library "limit"
  let some (.object object) := library.bindings[limit.index]! | throw (IO.userError "missing limit")
  ensure (object.initial.any (·.staticness == .global)) "generic-dependent staticness was lost"
  let (_, library) ← expression library "c = color'(green)"
  let (field, library) ← expression library "p.state"
  ensure (Semantic.staticValue library field == some (.enumeration 0)) "record field selection was not resolved"
  let (indexed, library) ← expression library "v(2)"
  ensure (Semantic.staticValue library indexed == some (.enumeration 0)) "descending array index uses wrong offset"
  let (slice, library) ← expression library "v(2 downto 1)"
  ensure (slice.type == library.subtypes[(← subtypeOf library "bits").index]!.base) "slice changed nominal identity"
  let (nestedIndex, library) ← expression library "p.data(2)"
  ensure (Semantic.staticValue library nestedIndex == some (.enumeration 1)) "record-array indexing failed"
  let some pointer := library.names.declarations.find? (·.name.spelling == "pointer")
    | throw (IO.userError "missing local pointer")
  let .ok tree := parse .expression "pointer.all.state" | throw (IO.userError "invalid dereference")
  let (deref, library) ← must (Semantic.analyzeExpression library (library.names.point pointer.scope) tree)
  ensure (deref.type == library.subtypes[color.index]!.base) "explicit dereference lost its designated record"
  let (length, library) ← expression library "nibble'length"
  ensure (Semantic.staticValue library length == some (.number 4)) "array length attribute is incorrect"
  let (left, library) ← expression library "nibble'left"
  ensure (Semantic.staticValue library left == some (.number 3)) "descending left bound attribute is incorrect"
  let (pos, library) ← expression library "color'pos(blue)"
  ensure (Semantic.staticValue library pos == some (.number 2)) "enumeration position attribute is incorrect"
  let (event, library) ← expression library "sample'stable(1 ns)"
  ensure (event.staticness == .dynamic) "signal history attribute was folded"
  let (_, library) ← expression library "f(c)"
  let (_, library) ← expression library "f(extra => 2, x => 4)"
  let (_, library) ← expression library "f(4)"
  let (_, library) ← expression library "rising_edge(sample)"
  let (aggregate, library) ← expression library "(others => '1')" (some (← subtypeOf library "nibble"))
  ensure (aggregate.type == indexed.type || aggregate.type == library.subtypes[(← subtypeOf library "nibble").index]!.base) "aggregate is not typed as its context"
  badExpression library "color'(other)" .typeMismatch
  badExpression library "other = c" .typeMismatch
  badExpression library "f(c, 2)" .typeMismatch
  badExpression library "f(x => 1, x => 2)" .typeMismatch
  badExpression library "f(x => 1, 2)" .typeMismatch
  badExpression library "rising_edge('1')" .typeMismatch
  badExpression library "p.absent" .unresolvedName
  badExpression library "v(true)" .typeMismatch
  badExpression library "c'event" .typeMismatch
  badExpression library "nibble'length(2)" .typeMismatch
  badExpression library "sample'event(1)" .typeMismatch
  badExpression library "sample'stable(-1 ns)" .invalidLiteral
  badExpression library "(0 => '1', 0 => '0', others => '0')" .typeMismatch (some (← subtypeOf library "nibble"))
  badExpression library "(0 => '1')" .typeMismatch (some (← subtypeOf library "nibble"))
  badExpression library "(state => red)" .typeMismatch (some (← subtypeOf library "packet"))
  badExpression library "(state => red, state => green, data => \"1100\")" .typeMismatch (some (← subtypeOf library "packet"))
  badExpression library "(others => '1')" .typeMismatch (some (← subtypeOf library "bits"))
  return library

/-- Check exact arithmetic, subtype bounds and rejected conversions. -/
private def numericAndConstraints : IO Unit := do
  let library ← analyze "
    subtype narrow is integer range 1 to 3;
    subtype small_real is real range 0.0 to 1.0;
    constant decimal : real := 0.1 + 0.2;
    constant converted : real := real(1);
    constant power : real := 2.0 ** 3;
    constant based : integer := 16#F# + 1;
    constant division : integer := -7 / 3;
    constant remainder : integer := (-7) rem 3;
    constant modulus : integer := (-7) mod 3;
    constant rounded : integer := integer(2.5);
    constant less : boolean := 1 < 2;
    type small is range 0 to 7;
    constant intermediate : small := 6 + 6 - 6;
    constant inferred : bit_vector := \"101\";
    constant hex : bit_vector(7 downto 0) := X\"a5\";
    subtype backwards is integer range 7 downto 0;
    constant prior : integer := backwards'leftof(3);
    type matrix is array(1 to 2, 1 to 3) of integer;
    signal table_value : matrix;
  "
  -- 0x3FD3333333333334 is the binary64 sum after rounding both operands.
  ensure ((← constant library "decimal") == some (.number (1351079888211149 / 4503599627370496)))
    "REAL constant folding lost the binary64 rounding step"
  ensure ((← constant library "converted") == some (.number 1)) "explicit integer-to-real conversion failed"
  ensure ((← constant library "power") == some (.number 8)) "real exponent did not accept an integer exponent"
  ensure ((← constant library "based") == some (.number 16)) "based literal arithmetic failed"
  ensure ((← constant library "division") == some (.number (-2))) "integer division does not truncate toward zero"
  ensure ((← constant library "remainder") == some (.number (-1))) "rem sign is wrong"
  ensure ((← constant library "modulus") == some (.number 2)) "mod sign is wrong"
  ensure ((← constant library "rounded") == some (.number 3)) "real-to-integer conversion rounding is wrong"
  ensure ((← constant library "intermediate") == some (.number 6)) "intermediate arithmetic was checked against the first subtype"
  ensure ((← constant library "prior") == some (.number 4)) "leftof ignored descending subtype direction"
  ensure ((← constant library "hex") == some (.array [.enumeration 1, .enumeration 0, .enumeration 1, .enumeration 0, .enumeration 0, .enumeration 1, .enumeration 0, .enumeration 1])) "hex bit string expansion failed"
  let (length, _) ← expression library "inferred'length"
  ensure (Semantic.staticValue library length == some (.number 3)) "constant did not infer initializer bounds"
  let (element, library) ← expression library "table_value(1, 2)"
  ensure (element.type == Semantic.Builtin.integer) "multidimensional indexing failed"
  badExpression library "1 / 0" .invalidLiteral (some (← subtypeOf library "narrow"))
  let expected ← subtypeOf library "narrow"
  badExpression library "0" .typeMismatch (some expected)
  badExpression library "2.0" .typeMismatch (some expected)
  badExpression library "1.25" .typeMismatch (some (← subtypeOf library "small_real"))
  let badCases := [
    "type one is (a,b); type two is (a,b); constant x : one := two'(a);",
    "constant x : real := 1;",
    "constant x : real := 1.0 + 1;",
    "constant x : boolean := 1 < 2.0;",
    "subtype s is integer range 0 to 2; constant x : s := 3;",
    "type r is range 0 to 7; subtype bad is r range 0 to 8;",
    "type v is array(boolean range <>) of bit; signal x : v(0 to 1);",
    "type v is array(natural range <>) of bit; signal x : v(3 downto 0) := \"101\";",
    "type v is array(real range <>) of bit;",
    "procedure p is type f is file of integer; variable v : f; begin null; end procedure;",
    "file f : integer;",
    "signal unconstrained : bit_vector := \"10\";",
    "procedure p is variable unconstrained : bit_vector := \"10\"; begin null; end procedure;",
    "type f is file of integer; type r is record bad : f; end record;",
    "function f(variable v : integer) return integer;",
    "procedure p is type x; variable bad : x; type x is record value : integer; end record; begin null; end procedure;"
  ]
  for text in badCases do expectError .typeMismatch (Semantic.analyzeFiles [← file (design text)])
  -- The mode and nominal parameter types agree in all three bodies.
  -- Conformance also requires matching grouping and explicit keywords.
  for params in ["x : integer; y : integer", "x, y : in integer", "constant x, y : integer"] do
    let mismatch ← file (design s!"procedure p(x, y : integer);
      procedure p({params}) is begin null; end procedure;")
    expectError .invalidBinding (Semantic.analyzeFiles [mismatch])
  let _ ← analyze "procedure p(x, y : integer);
    procedure p(X, Y : INTEGER) is begin null; end procedure;"
  let duplicate ← file (design "type x is (a,a);")
  expectError .duplicate (Semantic.analyzeFiles [duplicate])

/-- Check cross-library visibility, declaration completion and recursive access types. -/
private def completionsAndPackages : IO Unit := do
  let package ← file "package p is type t is (a,b); function f(x : t) return t; end;
    package body p is function f(x : t) return t is begin return x; end; end;" "devices"
  let consumer ← file "
    library devices; use devices.p.all;

    entity t is
    end;

    architecture a of t is constant value : devices.p.t := b; begin end;"
  let library ← must (Semantic.analyzeFiles [consumer,package])
  ensure (library.names.declarations.any (·.completionOf.isSome)) "package body signature was not linked to its declaration"
  ensure ((← constant library "value") == some (.enumeration 1)) "selected package type was not analyzed"
  let forward ← analyze "type node; type node_link is access node;
    type node is record tail : node_link; value : integer; end record;
    procedure inspect is
      variable root : node_link := null;
    begin
      null;
    end procedure;"
  ensure (!forward.types.any (fun t => t.shape == .incomplete)) "legal access recursion left an incomplete type"
  let body ← analyze "function f(x : integer) return integer;
    function f(x : integer) return integer is begin return x+1; end; constant c : integer := f(2);"
  ensure (body.names.declarations.any (·.completionOf.isSome)) "same-region subprogram completion not linked"

/-- Matching a profile alone does not establish lexical conformance. -/
private def defaultConformance : IO Unit := do
  let spec := "function f(x : integer := 10) return integer;"
  let body := fun (arg : String) => spec ++
    s!" function f({arg}) return integer is begin return x; end;"
  discard (analyze (body "x : std.standard.integer := 16#A#"))
  for param in ["x : integer := 11", "x : integer := 5 + 5", "x : integer",
      "x : in integer := 10", "y : integer := 10"] do
    expectError .invalidBinding (Semantic.analyzeFiles [← file (design (body param))])

/-- The suffix of an expanded name must denote the original declaration.
Shadowing is significant even for equal constants and identical ranges. -/
private def expandedConformance : IO Unit := do
  let fixture := fun (before arg value result : String) => file s!"package limits is
  constant count : integer := 10;
  subtype height is integer;
end package;

use work.limits.all;

entity bench is
end entity;

architecture rtl of bench is
  subtype length is integer;
  function f(x : height := count) return height;
  {before}
  function f(x : {arg} := {value}) return {result} is
  begin
    return x;
  end function;
begin
  assert f = 10 severity failure;
end architecture;"
  let shadow := "constant count : integer := 10;"
  let expanded ← fixture shadow "work.limits.height" "work.limits.count" "work.limits.height"
  discard (must (Semantic.analyzeFiles [expanded]))
  for source in [← fixture shadow "height" "count" "height",
      ← fixture "subtype height is integer;" "height" "count" "height",
      ← fixture "" "length" "count" "height", ← fixture "" "height" "count" "length"] do
    expectError .invalidBinding (Semantic.analyzeFiles [source])
  let deferred ← file "package deferred is
  constant n : integer;
end package;

package body deferred is
  constant n : std.standard.integer := 10;
end package body;"
  discard (must (Semantic.analyzeFiles [deferred]))

/-- Retain allocator initializers and diagnose parsed forms that still need analysis. -/
private def librarySyntax : IO Unit := do
  let library ← analyze "type ptr is access integer;"
  let sid ← subtypeOf library "ptr"
  let (value, updated) ← expression library "new integer'(42)" (some sid)
  let .allocate _ (some initial) := value.term
    | throw (IO.userError "missing qualified allocator initializer")
  ensure (Semantic.staticValue updated initial == some (.number 42)) "allocator value changed"
  badExpression library "new bit'('1')" .typeMismatch (some sid)
  let wire ← file (design "subtype wire is (resolve_bit) bit_vector;")
  expectError .unresolvedName (Semantic.analyzeFiles [wire])
  let pkg ← file "package p is generic (package i is new work.template generic map (<>)); end;"
  expectError .unresolvedName (indexFiles [pkg])

/-- Use aliases in value, operator and function position. A later overload of
the original name cannot change the declaration captured by an earlier alias. -/
private def aliases : IO Unit := do
  let library ← analyze "
    type shade is (dark, light);
    type other is (light, dark);
    alias bright is light [return shade];
    alias bright is light [return other];
    alias 'Z' is dark [return shade];
    constant white : shade := bright;
    constant pale : other := bright;
    constant black : shade := 'Z';
    alias add is \"+\" [natural, integer return integer];
    alias \"*\" is add [integer, integer return natural];
    constant product : integer := 2 * 3;
    constant explicit_call : integer := \"*\"(3, 4);
    function pick(x : integer) return boolean;
    function pick(x : integer) return bit;
    alias choose is pick [integer return boolean];
    alias choose is pick [integer return bit];
    alias choose is pick [natural return bit];
    alias pick is pick [integer return bit];
    constant b : boolean := choose(1);
    constant v : bit := choose(1);
    function f return bit;
    alias g is f [return bit];
    function f return boolean;
    constant single : bit := g;
    alias first_name is white;
    alias second_name is first_name;
    constant copy : shade := second_name;"
  for (name, value) in [("white", 1), ("pale", 0), ("black", 0), ("copy", 1)] do
    ensure ((← constant library name) == some (.enumeration value)) s!"wrong literal for {name}"
  ensure ((← constant library "product") == some (.number 5)) "infix alias called multiplication"
  ensure ((← constant library "explicit_call") == some (.number 7)) "quoted operator call lost its target"
  badExpression library "choose(1)" .ambiguous
  let (g, _) ← expression library "g"
  let .call (.declaration target) [] := g.term | throw (IO.userError "missing nullary call")
  let id ← find library "g"
  ensure (library.bindings[id.index]! == some (.alias_ target)) "call bypassed the selected function"
  let broken := library.bindings.set! id.index (some (.alias_ (← find library "white")))
  expectError .invalidCore (Semantic.validateLibrary {library with bindings := broken})

/-- Require exact signatures, declaration-point visibility and legal designators.
Invalid overloads must fail even when there are no calls to the alias. -/
private def invalidAliases : IO Unit := do
  for (code, decl) in [
      (ErrorCode.duplicate, "procedure p(x : integer); procedure q(x : integer);
        alias a is p [integer]; alias a is q [natural];"),
      (.duplicate, "constant x, y : integer := 2; alias a is x; alias a is y;"),
      (.typeMismatch, "function f return bit; alias a is f [];"),
      (.typeMismatch, "function f return bit; alias a is f;"),
      (.typeMismatch, "procedure p; alias a is p [return bit];"),
      (.typeMismatch, "procedure p(x : bit); alias a is p [integer]; procedure p(x : integer);"),
      (.typeMismatch, "procedure p; alias \"+\" is p [];"),
      (.typeMismatch, "function f return bit; alias 'Q' is f [return bit];"),
      (.typeMismatch, "function f return bit; alias \"*\" is f [return bit];"),
      (.typeMismatch, "alias a is true;"),
      (.typeMismatch, "constant x : integer := 2; alias a is x [return integer];"),
      (.unresolvedName, "alias a is missing [bit];"),
      (.unresolvedName, "procedure p; alias a is p [missing];")] do
    expectError code (Semantic.analyzeFiles [← file (design decl)])
  let packages ← file "
    package p is procedure f; end;
    package q is procedure f; end;
    use work.p.all; use work.q.all;
    package r is alias a is f []; end;"
  expectError .ambiguous (Semantic.analyzeFiles [packages])

/-- Corrupt otherwise valid tables and expressions to exercise the independent checker. -/
private def mutations (library : Semantic.Library) : IO Unit := do
  expectError .invalidCore (Semantic.validateLibrary {library with types := #[]})
  expectError .invalidCore (Semantic.validateLibrary {library with subtypes := #[]})
  let sid ← subtypeOf library "color"
  let expr : Semantic.Expr := {type := library.subtypes[sid.index]!.base, term := .literal (.enumeration 9999)}
  expectError .invalidCore (Semantic.validateExpression library 1024 expr)
  let (attr, updated) ← expression library "nibble'length"
  expectError .invalidCore (Semantic.validateExpression updated 1024 {attr with type := Semantic.Builtin.bit})
  let (value, updated) ← expression library "p.state"
  expectError .invalidCore (Semantic.validateExpression updated 1024 {value with type := Semantic.Builtin.integer})

/-- All objects in a group hide outer homographs before any initializer can
refer to the new objects. An earlier declaration still sees the outer name. -/
private def initializerVisibility : IO Unit := do
  let source (declarations : String) := design s!"constant seed : integer := 3;
    procedure sample is
      {declarations}
    begin
      null;
    end procedure;"
  for group in ["seed", "other, seed", "seed, other"] do
    let invalid ← file (source s!"variable {group} : integer := SEED + 1;")
    expectError .unresolvedName (Semantic.analyzeFiles [invalid])
  let valid ← file (source "constant start : integer := seed;
      variable seed : integer := start + 1;")
  discard (must (Semantic.analyzeFiles [valid]))

/-- Exercise nominal types, overload resolution and expression validation. -/
def run : IO Unit := do
  let _ ← must (Semantic.analyzeCheckedFiles Fixtures.types)
  let _ ← must (Semantic.analyzeCheckedFiles Fixtures.scopes)
  let general ← must (Semantic.analyzeFiles Fixtures.scopes)
  ensure (general.pendingBodies.length == 5) "statement bodies were silently marked analyzed"
  let library ← userTypes
  initializerVisibility
  numericAndConstraints
  completionsAndPackages
  defaultConformance
  expandedConformance
  librarySyntax
  aliases
  invalidAliases
  mutations library
  IO.println "Semantic tests passed: nominal types, subtypes, symbolic bounds, packages, overloads, composites, physical units, exact arithmetic, and validator checks."

end LeanVHDL.ResolvedCore.SemanticTests
