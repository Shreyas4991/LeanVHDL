/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.CircuitIR.Synthesis.Hierarchy
import LeanVHDLTest.CircuitIR.Synthesis.Memory
import LeanVHDLTest.CircuitIR.Synthesis.Optimization
import LeanVHDLTest.CircuitIR.Synthesis.Partial
import LeanVHDLTest.CircuitIR.Synthesis.PortConversions
import LeanVHDLTest.CircuitIR.Synthesis.Processes

/-!
# Comparing VHDL simulation and extracted circuits

These fixtures drive the VHDL simulator and the Boolean machine with the
same binary inputs. Each design has one input vector and one output vector
so the optional external simulators can reuse the same stimuli and ordering.
Clock transitions occupy their own samples. Each report observes settled data.
-/

namespace LeanVHDLTest.Synthesis

open LeanVHDL ResolvedCore CircuitIR.Netlist VHDLFrontEnd

/-- Opposite-polarity latch banks with implicit and explicit holds.
X carries the enable followed by two data bits. -/
def latches : Fixture := {
  name := "latches", inputs := 3, outputs := 4
  vectors := ["000", "011", "001", "101", "111", "110", "010", "000", "100"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity latches is
      port (x : in std_logic_vector(2 downto 0); y : out std_logic_vector(3 downto 0) := "0000");
    end entity;

    architecture rtl of latches is
    begin
      process(all)
      begin
        if x(2) = '1' then
          y(3 downto 2) <= x(1 downto 0);
        end if;
      end process;
      y(1 downto 0) <= x(1 downto 0) when x(2) = '0' else y(1 downto 0);
    end architecture;
  |] }

/-- X contains clock, active-low reset, enable and data. A two-stage
pipeline checks that a register sees the previous value of its predecessor. -/
def pipeline : Fixture := {
  name := "pipeline", inputs := 4, outputs := 3
  vectors := ["0000","0100","0111","1111","0111","0110","1110","0110",
    "0101","1101","1001","1101","0101","0111","1111"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity pipeline is
      port (x : in std_logic_vector(3 downto 0); y : out std_logic_vector(2 downto 0) := "000");
    end entity;

    architecture rtl of pipeline is
    begin
      process(x)
      begin
        if x(2) = '0' then
          y(2 downto 1) <= (others => '0');
        elsif rising_edge(x(3)) then
          if x(1) = '1' then
            y(2) <= x(0);
            y(1) <= y(2);
          end if;
        end if;
      end process;

      process(x)
      begin
        if falling_edge(x(3)) then
          if x(2) = '0' then y(0) <= '0'; else y(0) <= x(0); end if;
        end if;
      end process;
    end architecture;
  |] }

/-- Count through overflow, hold the result and then reset synchronously.
The temporary exposes the carry as well as the wrapped feedback bits. -/
def counter : Fixture := {
  name := "counter", inputs := 3, outputs := 4
  vectors := ["000"] ++ (List.replicate 9 ["001", "101"]).flatten ++
    ["001", "000", "100", "000", "011", "111"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity counter is
      port (x : in std_logic_vector(2 downto 0); y : out std_logic_vector(3 downto 0) := "0000");
    end entity;

    architecture rtl of counter is
    begin
      process(x)
        variable sum : unsigned(3 downto 0);
      begin
        if rising_edge(x(2)) then
          sum := resize(unsigned(y(2 downto 0)), 4) + 1;
          if x(1) = '1' then
            y <= (others => '0');
          elsif x(0) = '1' then
            y(3) <= sum(3);
            y(2 downto 0) <= std_logic_vector(sum(2 downto 0));
          end if;
        end if;
      end process;
    end architecture;
  |] }

/-- Exhaust all pairs of three-bit operands with different signed interpretations. -/
def arithmetic : Fixture := {
  name := "arithmetic", inputs := 6, outputs := 22, vectors := sweep 6
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity arithmetic is
      port (x : in std_logic_vector(5 downto 0); y : out std_logic_vector(21 downto 0));
    end entity;

    architecture rtl of arithmetic is
      signal a, b : unsigned(2 downto 0);
    begin
      a <= unsigned(x(5 downto 3));
      b <= unsigned(x(2 downto 0));
      y(21) <= '1' when a < 8 else '0';
      y(20) <= '1' when signed(a) > -5 else '0';
      y(19 downto 17) <= std_logic_vector(a + 1);
      y(16 downto 13) <= std_logic_vector(resize(a, 4) + b);
      y(12 downto 10) <= std_logic_vector(a - b);
      y(9 downto 7) <= std_logic_vector(shift_right(signed(a), 1));
      y(6 downto 4) <= std_logic_vector(rotate_left(b, 1));
      y(3) <= '1' when a < b else '0';
      y(2) <= '1' when signed(a) >= signed(b) else '0';
      y(1 downto 0) <= std_logic_vector(resize(signed(a), 2));
    end architecture;
  |] }

/-- Exercise selection priority, temporary substitution and signal assignment order. -/
def decoder : Fixture := {
  name := "decoder", inputs := 4, outputs := 3, vectors := sweep 4
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity decoder is
      port (x : in std_logic_vector(3 downto 0); y : out std_logic_vector(2 downto 0));
    end entity;

    architecture rtl of decoder is
    begin
      process(all)
        variable v : std_logic_vector(1 downto 0);
      begin
        v := x(1 downto 0);
        y(2) <= '0';
        case x(3 downto 2) is
          when "00" => v := not v;
          when "01" => v := v xor "10";
          when "10" => y(2) <= '1';
          when others => v := x(0) & x(1);
        end case;
        for i in 1 downto 0 loop
          y(i) <= v(1 - i);
        end loop;
      end process;
    end architecture;
  |] }

/-- A descending array with asynchronous read and registered read-before-write. -/
def bank : Fixture := {
  name := "bank", inputs := 6, outputs := 4
  vectors := ["000000", "010110", "110110", "010110", "011101", "111101", "011101",
    "010111", "110111", "010111", "001100", "101100", "001100", "000100", "100100"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity bank is
      port (x : in std_logic_vector(5 downto 0); y : out std_logic_vector(3 downto 0));
    end entity;

    architecture rtl of bank is
      type words is array (3 downto 0) of std_logic_vector(1 downto 0);
      signal ram : words := (others => "00");
      signal prev : std_logic_vector(1 downto 0) := "00";
    begin
      process(x)
      begin
        if rising_edge(x(5)) then
          if x(4) = '1' then
            ram(to_integer(unsigned(x(3 downto 2)))) <= x(1 downto 0);
          end if;
          prev <= ram(to_integer(unsigned(x(3 downto 2))));
        end if;
      end process;

      y <= prev & ram(to_integer(unsigned(x(3 downto 2))));
    end architecture;
  |] }

/-- All three-bit signed and unsigned operand pairs with a nonzero divisor. -/
def wide : Fixture := {
  name := "wide", inputs := 6, outputs := 27
  vectors := (sweep 6).filter fun bits => !bits.endsWith "000"
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity wide is
      port (x : in std_logic_vector(5 downto 0); y : out std_logic_vector(26 downto 0));
    end entity;

    architecture rtl of wide is
      signal a, b : unsigned(2 downto 0);
    begin
      a <= unsigned(x(5 downto 3));
      b <= unsigned(x(2 downto 0));
      y(26 downto 21) <= std_logic_vector(a * b);
      y(20 downto 15) <= std_logic_vector(signed(a) * signed(b));
      y(14 downto 12) <= std_logic_vector(a / b);
      y(11 downto 9) <= std_logic_vector(a rem b);
      y(8 downto 6) <= std_logic_vector(signed(a) / signed(b));
      y(5 downto 3) <= std_logic_vector(signed(a) rem signed(b));
      y(2 downto 0) <= std_logic_vector(signed(a) mod signed(b));
    end architecture;
  |] }

/-- Two specializations of the same child, each containing a further instance. -/
def nested : Fixture := {
  name := "nested", inputs := 3, outputs := 2
  vectors := ["000","100","000","001","101","001","010","110","010","011","111"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity stage is
      generic (invert : boolean);
      port (d : in std_logic; q : out std_logic);
    end entity;

    architecture rtl of stage is
    begin
      q <= not d when invert else d;
    end architecture;

    library ieee; use ieee.std_logic_1164.all;

    entity lane is
      generic (invert : boolean);
      port (clk, d : in std_logic; q : out std_logic := '0');
    end entity;

    architecture rtl of lane is
      signal a : std_logic;
    begin
      u : entity work.stage generic map (invert) port map (q => a, d => d);
      process(clk)
      begin
        if rising_edge(clk) then
          q <= a;
        end if;
      end process;
    end architecture;

    library ieee; use ieee.std_logic_1164.all;

    entity nested is
      port (x : in std_logic_vector(2 downto 0); y : out std_logic_vector(1 downto 0));
    end entity;

    architecture rtl of nested is
    begin
      first : entity work.lane generic map (true) port map (x(2), x(0), y(1));
      second : entity work.lane generic map (false) port map (x(2), x(1), y(0));
    end architecture;
  |] }

/-- Exercise nested word operands, variable shifts and signed conversion. -/
def cascade : Fixture := {
  name := "cascade", inputs := 5, outputs := 27, vectors := sweep 5
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity cascade is
      port (x : in std_logic_vector(4 downto 0); y : out std_logic_vector(26 downto 0));
    end entity;

    architecture rtl of cascade is
      signal a, b : unsigned(2 downto 0);
    begin
      a <= unsigned(x(4 downto 2));
      b <= unsigned('0' & x(1 downto 0));
      y(26 downto 21) <= std_logic_vector((a + 1) * (b + 1));
      y(20 downto 15) <= std_logic_vector((a * b) / (b + 1));
      y(14 downto 12) <= std_logic_vector(shift_right(signed(a), to_integer(b)));
      y(11 downto 9) <= std_logic_vector(rotate_left(a, to_integer(b)));
      y(8 downto 6) <= std_logic_vector(a sll to_integer(b));
      y(5 downto 3) <= std_logic_vector(abs signed(a));
      y(2 downto 0) <= std_logic_vector(to_signed(to_integer(signed(a)), 3));
    end architecture;
  |] }

/-- Check signed alignment, ties to even, wrapping and saturation. -/
def quantizer : Fixture := {
  name := "quantizer", inputs := 5, outputs := 18, vectors := sweep 5
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.fixed_float_types.all; use ieee.fixed_pkg.all;

    entity quantizer is
      port (x : in std_logic_vector(4 downto 0); y : out std_logic_vector(17 downto 0));
    end entity;

    architecture rtl of quantizer is
      signal a : sfixed(1 downto -1);
      signal b : sfixed(0 downto -1);
      signal product : sfixed(2 downto -2);
    begin
      a <= to_sfixed(x(4 downto 2), 1, -1);
      b <= to_sfixed(x(1 downto 0), 0, -1);
      product <= a * b;
      y(17 downto 13) <= to_slv(product);
      y(12 downto 9) <= to_slv(a + b);
      y(8 downto 5) <= to_slv(a - b);
      y(4 downto 3) <= to_slv(resize(product, 0, -1));
      y(2 downto 1) <= to_slv(resize(product, 0, -1, fixed_wrap, fixed_truncate));
      y(0) <= '1' when a < b else '0';
    end architecture;
  |] }

/-- Keep caller variables separate from function and procedure locals. -/
def processes : Fixture := {
  name := "processes", inputs := 4, outputs := 4, vectors := sweep 4
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all; use ieee.numeric_std.all;

    entity processes is
      port (x : in std_logic_vector(3 downto 0); y : out std_logic_vector(3 downto 0));
    end entity;

    architecture rtl of processes is
      subtype nibble is std_logic_vector(3 downto 0);

      function mix(a : nibble) return nibble is
        variable t : nibble;
      begin
        t := a xor "0110";
        if a(3) = '1' then
          t(1 downto 0) := a(3 downto 2);
        end if;
        return t;
      end function;

      procedure swap(variable v : inout nibble) is
        variable t : std_logic;
      begin
        t := v(0);
        v(0) := v(3);
        v(3) := t;
      end procedure;
    begin
      process(all)
        variable t : nibble;
        variable u : std_logic_vector(4 to 7);
      begin
        t := mix(x);
        swap(t);
        u(4 to 5) := t(1 downto 0);
        u(6) := t(3);
        u(7) := t(2);
        if x(2) = '0' then
          u(5) := u(4) xor u(7);
        end if;
        y <= u;
      end process;
    end architecture;
  |] }

/-- Two instances of the same generic package use opposite index directions
and nonzero bounds. The four selected outputs must reverse the input bits. -/
def window : Fixture := {
  name := "window", inputs := 4, outputs := 4, vectors := sweep 4
  source := [vhdl|
    package storage is
      generic (type item);
      subtype element is item;
    end package;

    library ieee;
    use ieee.std_logic_1164.all;

    entity window is
      port (x : in std_logic_vector(3 downto 0); y : out std_logic_vector(3 downto 0));
    end entity;

    architecture rtl of window is
      package words is new work.storage generic map (item => std_logic_vector(7 downto 4));
      package lanes is new work.storage generic map (std_logic_vector(1 to 4));
      signal a : words.element;
      signal b : lanes.element;
    begin
      a <= x;
      b <= a;
      y(3) <= a(4);
      y(2) <= b(3);
      y(1) <= a(6);
      y(0) <= b(1);
    end architecture;
  |] }

/-- Shared designs for native and external comparisons. -/
def fixtures : List Fixture :=
  [sharing, taps, simplifications, registerPair, tiles, mappedInput, mappedOutput, mappedBus,
    mappedBuffer, bridge, formals, sequencer, phases,
    distances, ratios, priority, history, domains, dual, controller,
    cascade, quantizer, processes, window,
    bank, wide, nested, latches, pipeline, counter, arithmetic, decoder]

/-- Supply stable binary inputs and let the event-driven simulator settle. -/
def Fixture.bench (f : Fixture) : String :=
  let steps := f.vectors.map fun x => s!"    x <= \"{x}\"; wait for 1 ns; report \"sample \" & to_string(y);"
  s!"library ieee; use ieee.std_logic_1164.all;

entity bench is
end entity;

architecture sim of bench is
  signal x : std_logic_vector({f.inputs - 1} downto 0) := \"{f.vectors.head!}\";
  signal y : std_logic_vector({f.outputs - 1} downto 0);
begin
  u : entity work.{f.name} port map (x, y);
  process
  begin
{String.intercalate "\n" steps}
    wait;
  end process;
end architecture;"

/-- Fail if the first difference is a changed bit, a missing sample or an extra sample. -/
def Fixture.compare (f : Fixture) (tool : String) (expected actual : List String) : IO Unit := do
  unless expected.length == f.vectors.length && actual.length == expected.length do
    throw (IO.userError s!"{f.name}: {tool} returned {actual.length} samples, VHDL returned {expected.length} for {f.vectors.length} inputs")
  for x in f.vectors, y in expected, z in actual, i in [:expected.length] do
    unless y == z && z.length == f.outputs do
      throw (IO.userError s!"{f.name} sample {i} input {x}: expected {y}, got {z} from {tool}")

/-- Check that literal encodings and array boundaries survive extraction.
The two state representations must produce identical external samples. -/
private def checkStructure (f : Fixture) (files : List SourceFile) (machine : Machine)
    (text : String) (expected : List String) : IO Unit := do
  if ["bank","dual","sequencer"].contains f.name then
    let [mem] := machine.memories | throw (IO.userError s!"missing memory in {f.name}")
    let depth := if f.name == "dual" then 3 else 4
    unless mem.width == 2 && mem.rows.length == depth && text.contains "_ram" do
      throw (IO.userError s!"lost array bounds for {f.name}")
    if f.name == "dual" && !text.contains "_rom" then throw (IO.userError "missing ROM")
  if ["controller","sequencer"].contains f.name then
    let hot ← IO.ofExcept (Machine.compile files {entity := f.name} (encoding := .oneHot))
    let [binary] := machine.stateRegisters | throw (IO.userError "missing binary state")
    let [oneHot] := hot.stateRegisters | throw (IO.userError "missing one-hot state")
    unless binary.lanes.length == 2 && oneHot.lanes.length == 3 &&
        oneHot.codes.map Prod.snd == [[true,false,false],[false,true,false],[false,false,true]] do
      throw (IO.userError "wrong encoding for three states")
    f.compare "one-hot" expected (← IO.ofExcept (hot.runBits f.vectors))
    f.compare "one-hot optimized" expected (← IO.ofExcept (hot.runOptimized f.vectors))

/-- Execute the same reporting bench used by the external simulators.
Require a settled observation for every stimulus before comparing values. -/
def simulateSamples (name : String) (tree : CST.Tree) (source : String)
    (count : Nat) : IO (List String) := do
  let files : List SourceFile := [{name, tree}]
  let bench ← IO.ofExcept (SourceFile.ofText "bench.vhdl" source)
  let sources := files ++ [bench]
  let trace ← IO.ofExcept ((Simulation.runFiles sources {entity := "bench"}).mapError
    (SourceFile.formatDiagnostics sources name))
  if trace.hasErrors then throw (IO.userError s!"simulation failed in {name}")
  let values := trace.messages.toList.filterMap fun m =>
    if m.text.startsWith "sample " then some (m.text.dropPrefix "sample ").toString else none
  unless values.length == count && count > 0 do
    throw (IO.userError s!"{name}: expected {count} observations, got {values.length}")
  return values

/-- Check the machine against the VHDL simulator and return its verified outputs. -/
def Fixture.check (f : Fixture) : IO (List String) := do
  let files : List SourceFile := [{name := f.name, tree := f.source}]
  let expected ← simulateSamples f.name f.source f.bench f.vectors.length
  if f.name == window.name then
    f.compare "bit reversal" (f.vectors.map fun x => String.ofList x.toList.reverse) expected
  let machine ← IO.ofExcept (Machine.compile files {entity := f.name})
  f.compare "CircuitIR" expected (← IO.ofExcept (machine.runBits f.vectors))
  f.compare "optimized CircuitIR" expected (← IO.ofExcept (machine.runOptimized f.vectors))
  let text ← IO.ofExcept (synthesize f.source f.name)
  unless machine.toVerilog.toOption == some text do
    throw (IO.userError s!"inconsistent emission for {f.name}")
  checkStructure f files machine text expected
  f.checkHierarchy machine
  f.checkOptimization machine
  checkPartialSamples machine
  if f.name == "wide" then
    let unknown ← IO.ofExcept (machine.runBits ["111000"])
    unless unknown == ["000000000000XXXXXXXXXXXXXXX"] do
      throw (IO.userError "a zero divisor must leave division results unknown")
  return expected

/-- Reject unsafe feedback and incomplete wake-up conditions at extraction. -/
private def unsafeStorage : IO Unit := do
  for (body, reason) in [
      ("process(all) begin if en = '1' then q <= not q; end if; end process;",
        "transparent latch feedback"),
      ("process(clk) begin if rising_edge(clk) then q <= d; end if; end process; " ++
        "process(en) begin if rising_edge(en) then q <= d; end if; end process;",
        "multiple sources"),
      ("process(en) begin if en = '1' then q <= d; end if; end process;",
        "incomplete sensitivity list"),
      ("process(clk) begin if en = '0' then q <= '0'; elsif rising_edge(clk) then q <= d; end if; end process;",
        "missing clock or asynchronous reset")] do
    let file ← IO.ofExcept (SourceFile.ofText "unsafe.vhdl" s!"entity unsafe is
  port (clk, en, d : in bit; q : out bit);
end entity;

architecture rtl of unsafe is
begin
  {body}
end architecture;")
    let .error message := Machine.compile [file] {entity := "unsafe"}
      | throw (IO.userError s!"unexpected success for {body}")
    unless message.contains reason do throw (IO.userError message)

/-- A three-word bank needs a constrained address. An unchecked two-bit
address can select the nonexistent fourth word. -/
private def unsafeAddress : IO Unit := do
  let file ← IO.ofExcept (SourceFile.ofText "bounds.vhdl" "library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;

entity bounds is
  port (x : in unsigned(1 downto 0); q : out std_logic);
end entity;

architecture rtl of bounds is
  constant table_data : std_logic_vector(4 to 6) := \"101\";
begin
  q <= table_data(4 + to_integer(x));
end architecture;")
  let .error message := Machine.compile [file] {entity := "bounds"}
    | throw (IO.userError "decoder accepted an uncovered address")
  unless message.contains "exceed the array bounds" do throw (IO.userError message)

/-- Check the functions independently of both VHDL simulators. -/
private def checkPortConversions (f : Fixture) (values : List String) : IO Unit := do
  let check := fun expected => f.compare "port conversion truth table" expected values
  match f.name with
  | "mapped_input" => check ["10","01"]
  | "mapped_output" => check (["0","1","1","0"].flatMap fun parity =>
      (sweep 2).map (parity ++ ·))
  | "mapped_bus" => check ["1111","1001","0110","0000"]
  | "mapped_buffer" => check ["1","1","0","0","0","1","1"]
  | _ => pure ()

/-- Exercise the synthesis API without an external compiler. -/
def run : IO Unit := do
  preservation
  unsafeStorage
  unsafeAddress
  for f in fixtures do
    let values ← f.check
    checkPortConversions f values
    if f.name == "latches" then
      f.compare "latch truth table"
        ["0000","0011","0001","0101","1101","1001","1010","1000","0000"] values
    IO.println s!"{f.name}: {values.length} settled samples passed"

end LeanVHDLTest.Synthesis
