/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Examples.LeanFiles.SharedBus.Resolution

/-!
# IEEE.STD_LOGIC_1164 package and simulation tests

One timed VHDL process exercises every ordered pair of logic states through
real signal updates. Independent expected values distinguish resolution,
logical operators and edge detection. Other designs cover array direction,
overloads, stream operations and independent resolution declarations.
-/

namespace LeanVHDLTest.StandardLogic

open LeanVHDL LeanVHDL.ResolvedCore

/-- Fail with a specific package or simulation invariant. -/
private def ensure (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Set the prior clock level, wait for the drivers to settle, then inspect
the clock immediately after the transition. Equal levels produce no event. -/
vhdl pairs where
  library ieee; use ieee.std_logic_1164.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal lhs, rhs, wire, clk : std_logic := 'Z';
  begin
    wire <= lhs;
    wire <= rhs;

    process
      variable row : line;
      variable states : std_ulogic_vector(0 to 8) := "UX01ZWLH-";
    begin
      for i in 0 to 8 loop
        for j in 0 to 8 loop
          lhs <= states(i);
          rhs <= states(j);
          clk <= states(i);
          wait for 1 ns;
          clk <= states(j);
          wait for 0 ns;
          write(row, wire);
          write(row, lhs and rhs);
          write(row, lhs nand rhs);
          write(row, lhs or rhs);
          write(row, lhs nor rhs);
          write(row, lhs xor rhs);
          write(row, lhs xnor rhs);
          write(row, not lhs);
          write(row, rising_edge(clk));
          write(row, falling_edge(clk));
          writeline(output, row);
        end loop;
      end loop;
      wait;
    end process;
  end architecture;
end vhdl

/-- The resolver expectation is independent of the compiled VHDL table. -/
private def resolution : Array String := #[
  "UUUUUUUUU", "UXXXXXXXX", "UX0X0000X", "UXX11111X", "UX01ZWLHX",
  "UX01WWWWX", "UX01LWLWX", "UX01HWWHX", "UXXXXXXXX"]

/-- High impedance and unknown levels cannot form either half of an edge. -/
private def level : Char → Char
  | '0' | 'L' => '0'
  | '1' | 'H' => '1'
  | 'U' => 'U'
  | _ => 'X'

/-- Invert a strength-free level, retaining U and X. -/
private def invert : Char → Char
  | '0' => '1'
  | '1' => '0'
  | other => other

/-- A controlling zero or one overrides unknowns for AND or OR respectively. -/
private def expected (a b resolved : Char) : String :=
  let l := level a
  let r := level b
  let unknown := if l == 'U' || r == 'U' then 'U' else 'X'
  let conjunction := if l == '0' || r == '0' then '0'
    else if l == '1' && r == '1' then '1' else unknown
  let disjunction := if l == '1' || r == '1' then '1'
    else if l == '0' && r == '0' then '0' else unknown
  let exclusive := if [l,r].any (fun c => c == 'U' || c == 'X') then unknown
    else if l == r then '0' else '1'
  String.ofList [resolved, conjunction, invert conjunction, disjunction,
    invert disjunction, exclusive, invert exclusive, invert l] ++
    toString (l == '0' && r == '1') ++ toString (l == '1' && r == '0')

/-- Check the results through TEXTIO so that driver resolution and signal
history are tested along with all nine enumeration positions. -/
private def checkPairs : IO Unit := do
  let run ← IO.ofExcept (LeanVHDL.trace pairs)
  ensure (run.outputLines.size == 81 && run.timeFs == 81000000 && !run.hasErrors)
    "incomplete logic transition trace"
  let states := "UX01ZWLH-".toList
  for a in states, i in [:9] do
    for b in states, j in [:9] do
      let want := expected a b resolution[i]!.toList[j]!
      let got := run.outputLines[9 * i + j]!
      ensure (got == want) s!"pair {a}, {b} expected {want}, got {got}"

/-- Mix ascending and descending operands, aliases, reductions and shifts. -/
vhdl vectors where
  library ieee; use ieee.std_logic_1164.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal a : std_logic_vector(0 to 3) := "LH1Z";
    signal b : std_ulogic_vector(3 downto 0) := "1010";
    signal merged : std_logic_vector(3 downto 0);
  begin
    merged <= a;
    merged <= b;
    process
    begin
      wait for 1 ns;
      report to_string(merged);
      report to_string(to_x01(a));
      report to_string(to_x01z(a));
      report to_string(to_ux01(a));
      report to_string(to_01(a,'X'));
      report to_string(a and b);
      report to_string('0' or b);
      report to_string(a and '1');
      report to_string(and b);
      report to_string(a sll 2);
      report to_string(b srl 6);
      report to_string(b rol 1);
      report to_string(b sll -1);
      report to_string(b ror 1);
      report to_string(to_slv(bit_vector'("0110")));
      report to_hex_string(a);
      report to_ostring(b);
      report to_string(resolved(std_ulogic_vector'("ZL")));
      assert is_x(a);
      assert (nand b) = '1';
      assert (nor b) = '0';
      assert (xor b) = '0';
      assert (xnor b) = '1';
      assert not is_x(b);
      assert to_stdulogic(bit'('1')) = '1';
      assert to_x01z(std_ulogic'('Z')) = 'Z';
      assert to_ux01(std_ulogic'('U')) = 'U';
      assert to_01(std_ulogic'('X'), 'Z') = 'Z';
      assert to_bit(a(1)) = '1';
      assert to_bv(a, '1') = "0111";
      assert ?? a(1);
      wait;
    end process;
  end architecture;
end vhdl

/-- Matching equality applies wildcards before reducing the vector.
Ordering a dash and comparing unequal widths exercise assertion recovery. -/
vhdl matchingRelations where
  library ieee; use ieee.std_logic_1164.all;

  entity bench is
  end entity;

  architecture sim of bench is
    constant a : bit_vector := bit_vector'("10") & '0';
    constant b : bit_vector := a rol -1;
  begin
    process
      variable v : std_ulogic_vector(3 downto 0) := "U-XH";
      variable w : std_ulogic_vector(0 to 3) := "1U10";
      variable x : std_ulogic := '-';
      variable one : std_ulogic := '1';
    begin
      assert a'left = 0 and a'right = 2 and b = "010";
      assert (v ?= w) = '0' and (v ?/= w) = '1';
      w := "-U11";
      assert (v ?= w) = 'X';
      assert (x ?= one) = '1' and (one ?= 'H') = '1';
      assert (x ?< one) = 'X';
      assert (v ?= w(0 to 1)) = '0';
      assert to_string(true) = "true" and to_string(false) = "false";
      assert maximum(v, w) = w and minimum(w, v) = v;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

/-- Binary input preserves drive strength. Only a group of Zs prints as Z.
The final malformed scalar consumes the offending character and sets GOOD false. -/
vhdl streams where
  library ieee; use ieee.std_logic_1164.all; use std.textio.all;

  entity bench is
  end entity;

  architecture sim of bench is
  begin
    process
      variable row, result : line;
      variable bits : std_logic_vector(7 downto 0);
      variable state : std_ulogic;
      variable good : boolean;
    begin
      readline(input, row);
      read(row, state, good);
      assert good;
      write(result, state);
      bread(row, bits, good);
      assert good;
      bwrite(result, bits);
      hread(row, bits, good);
      assert good;
      hwrite(result, bits);
      oread(row, bits, good);
      assert good;
      owrite(result, bits);
      read(row, state, good);
      assert not good;
      write(result, row.all);
      writeline(output, result);
      wait;
    end process;
  end architecture;
end vhdl

/-- The selected resolver runs even on a single source. The IEEE resolver
preserves a lone dash and returns its initial value for an empty vector.
The six reductions also have defined results on empty input. -/
vhdl boundary where
  library ieee; use ieee.std_logic_1164.all;

  entity bench is
  end entity;

  architecture sim of bench is
    function count_drivers(drivers : std_ulogic_vector) return std_ulogic is
    begin
      if drivers'length = 1 then
        return 'H';
      end if;
      return 'X';
    end function;

    subtype counted is count_drivers std_ulogic;
    signal custom : counted := 'Z';
    signal dash : std_logic := 'Z';
  begin
    custom <= '0';
    dash <= '-';

    process
      variable empty : std_ulogic_vector(1 to 0);
    begin
      wait for 1 ns;
      assert custom = 'H';
      assert dash = '-';
      assert (and empty) = '1';
      assert (nand empty) = '0';
      assert (or empty) = '0';
      assert (nor empty) = '1';
      assert (xor empty) = '0';
      assert (xnor empty) = '1';
      assert resolved(empty) = 'Z';
      wait;
    end process;
  end architecture;
end vhdl

/-- An unresolved vector cannot accept competing sources on one element. -/
vhdl conflict where
  library ieee; use ieee.std_logic_1164.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal pins : std_ulogic_vector(1 downto 0);
  begin
    pins <= "00";
    pins(0) <= '1';
  end architecture;
end vhdl

/-- Check the package identity in both normal and explicitly ordered source indexes. -/
private def packageBindings : IO Unit := do
  let files : List SourceFile := [{name := "vectors", tree := vectors}]
  let index ← IO.ofExcept ((indexFiles files).mapError reprStr)
  let some pkg := index.logicPackage? | throw (IO.userError "missing quoted IEEE package")
  ensure (index.sources.size == 5 && index.sources[0]!.tree == vectors &&
    index.sources[4]!.tree == Standard.IEEE.stdLogic1164Body &&
    !index.externalPackages.contains pkg) "synthetic IEEE package or changed source order"
  let explicit ← IO.ofExcept ((indexStandardFiles index.sources.toList.reverse).mapError reprStr)
  let lib ← IO.ofExcept ((Semantic.analyzeIndex explicit).mapError reprStr)
  let some scope := lib.logicScope | throw (IO.userError "unlinked IEEE body")
  for type in [Semantic.Builtin.logic, Semantic.Builtin.logicVector] do
    let some id := lib.types[type.index]!.declaration
      | throw (IO.userError "IEEE type lacks a source declaration")
    let decl := lib.names.declarations[id.index]!
    ensure (decl.scope == scope && decl.origin.span.isSome && decl.origin.source == 1)
      "wrong IEEE declaration scope or span"
  ensure (Standard.IEEE.tables.profiles == 79) "unexpected number of public IEEE bodies"

/-- Exercise the ordinary simulation path and verify the rejected unresolved design. -/
def run : IO Unit := do
  packageBindings
  checkPairs
  let comparison ← IO.ofExcept (LeanVHDL.trace matchingRelations)
  ensure (comparison.messages.map (·.text) == #[
    "STD_LOGIC_1164: '-' operand for matching ordering operator",
    "parameters of '?=' array operator are not of the same length", "completed"] &&
    (comparison.messages.take 2).all (fun m => m.kind == .assertion && m.severity == .error))
    s!"matching relation results {repr comparison.messages}"
  let result ← IO.ofExcept (LeanVHDL.trace vectors)
  let got := result.messages.map (·.text)
  ensure (!result.hasErrors && got == #["1010", "011X", "011Z", "011X", "XXXX", "0010",
    "1010", "011X", "0", "1Z00", "0000", "0101", "0101", "0101", "0110", "X", "12", "L"])
    s!"unexpected vector results {repr got}"
  let io ← IO.ofExcept (LeanVHDL.trace streams (limits := {inputLines := [" H UX01_ZWL- Za 301 !end"]}))
  ensure (!io.hasErrors && io.outputLines == #["HUX01ZWL-ZA301end"])
    s!"unexpected IEEE stream conversion {repr io.outputLines}"
  let single ← IO.ofExcept (LeanVHDL.trace boundary)
  ensure (!single.hasErrors && single.timeFs == 1000000) "single driver or null reduction failed"
  let resolved ← IO.ofExcept (LeanVHDL.trace Examples.Resolution.source)
  ensure (!resolved.hasErrors && resolved.timeFs == 9000000) "local resolver affected IEEE resolution"
  let .error [diagnostic] := Simulation.runFiles [{name := "conflict", tree := conflict}] {entity := "bench"}
    | throw (IO.userError "expected unresolved vector conflict")
  ensure (diagnostic.code == .invalidDriver) s!"unexpected diagnostic {repr diagnostic}"
  IO.println "IEEE logic passed all 81 state pairs, vector, resolver and stream checks."

end LeanVHDLTest.StandardLogic
