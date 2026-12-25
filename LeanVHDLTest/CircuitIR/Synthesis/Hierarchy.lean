/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDLTest.CircuitIR.Synthesis.Fixture

/-!
# Hierarchical synthesis fixtures

The register pair uses a shared entity definition with independent state.
The generated component instances exercise bound component labels and
caller-side logic for static and dynamic port associations.
-/

namespace LeanVHDLTest.Synthesis

open LeanVHDL CircuitIR.Netlist VHDLFrontEnd

/-- Ascending record fields and a descending top-level vector are connected
by position. The two instances capture different values on the same edge. -/
def registerPair : Fixture := {
  name := "register_pair", inputs := 6, outputs := 4
  vectors := clocks ["00000","10110","01001","11100","10011","00000"]
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    package packets is
      type packet is record
        valid : std_logic;
        data : std_logic_vector(4 to 5);
      end record;
    end package;

    library ieee; use ieee.std_logic_1164.all; use work.packets.all;

    entity capture is
      port (clk : in std_logic; payload : in packet;
        q : out std_logic_vector(7 downto 6) := "00");
    end entity;

    architecture rtl of capture is
    begin
      process(clk)
      begin
        if rising_edge(clk) then
          if payload.valid = '1' then
            q <= payload.data;
          end if;
        end if;
      end process;
    end architecture;

    library ieee; use ieee.std_logic_1164.all; use work.packets.all;

    entity register_pair is
      port (x : in std_logic_vector(5 downto 0); y : out std_logic_vector(3 downto 0));
    end entity;

    architecture rtl of register_pair is
      signal a, b : packet;
    begin
      a.valid <= x(4);
      b.valid <= x(4);
      a.data <= x(3 downto 2);
      b.data <= x(1 downto 0);
      left_lane : entity work.capture port map (x(5), a, y(3 downto 2));
      right_lane : entity work.capture port map (payload => b, q => y(1 downto 0), clk => x(5));
    end architecture;
  |] }

/-- Generated component instances have identical local labels. Each static
and implicit expression must be driven in the enclosing module. -/
def tiles : Fixture := {
  name := "tiles", inputs := 3, outputs := 4
  vectors := sweep 3
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity tile is
      port (d, mask : in std_logic; q : out std_logic);
    end entity;

    architecture rtl of tile is
    begin
      q <= d and mask;
    end architecture;

    library ieee; use ieee.std_logic_1164.all;

    entity tiles is
      port (x : in std_logic_vector(2 downto 0); y : out std_logic_vector(3 downto 0));
    end entity;

    architecture rtl of tiles is
      component tile is
        port (d, mask : in std_logic; q : out std_logic);
      end component;
    begin
      lanes : for i in 0 to 2 generate
        u : tile port map (not x(i), '1', y(i));
      end generate;
      tied : entity work.tile port map (x(2), x(2), y(3));
    end architecture;
  |] }

/-- Two instances of a wire receive the same input through a user function
and a type conversion. Only the function should invert its input. -/
def mappedInput : Fixture := {
  name := "mapped_input", inputs := 1, outputs := 2
  vectors := sweep 1
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    entity wire_cell is
      port (d : in std_logic; q : out std_logic);
    end entity;

    architecture rtl of wire_cell is
    begin
      q <= d;
    end architecture;

    library ieee; use ieee.std_logic_1164.all;

    entity mapped_input is
      port (x : in std_logic_vector(0 downto 0); y : out std_logic_vector(1 downto 0));
    end entity;

    architecture rtl of mapped_input is
      function invert(b : std_logic) return std_logic is
      begin
        return not b;
      end function;
    begin
      child : entity work.wire_cell
        port map (
          d => invert(x(0)),
          q => y(1)
        );
      direct : entity work.wire_cell
        port map (
          d => std_logic(x(0)),
          q => y(0)
        );
    end architecture;
  |] }

/-- A package signal crosses two sibling entities without a formal port.
Flattening the producer leaves the consumer's private input in place. -/
def bridge : Fixture := {
  name := "bridge", inputs := 2, outputs := 2
  vectors := sweep 2
  source := [vhdl|
    library ieee; use ieee.std_logic_1164.all;

    package connections is
      signal channel : std_logic_vector(1 downto 0);
    end package;

    library ieee; use ieee.std_logic_1164.all; use work.connections.all;

    entity producer is
      port (d : in std_logic_vector(1 downto 0));
    end entity;

    architecture rtl of producer is
    begin
      channel <= not d;
    end architecture;

    library ieee; use ieee.std_logic_1164.all; use work.connections.all;

    entity consumer is
      port (q : out std_logic_vector(1 downto 0));
    end entity;

    architecture rtl of consumer is
    begin
      q(0) <= channel(1);
      q(1) <= channel(0);
    end architecture;

    library ieee; use ieee.std_logic_1164.all;

    entity bridge is
      port (x : in std_logic_vector(1 downto 0); y : out std_logic_vector(1 downto 0));
    end entity;

    architecture rtl of bridge is
    begin
      send : entity work.producer port map (x);
      receive : entity work.consumer port map (y);
    end architecture;
  |] }

/-- Exercise relative and absolute names, generate iterations and more
than one selection in the same design. -/
def Fixture.inlinePaths (f : Fixture) : List String :=
  match f.name with
  | "nested" => ["first", "nested.second.u"]
  | "register_pair" => ["right_lane"]
  | "tiles" => ["lanes(1).u"]
  | "mapped_bus" | "mapped_output" | "mapped_buffer" => ["child"]
  | "bridge" => ["send"]
  | _ => []

/-- A typo must fail before the exporter emits a partial hierarchy. -/
private def checkSelections (machine : Machine) : IO Unit := do
  for (paths,reason) in [(["absent"],"unknown"), (["nested"],"top entity"),
      (["first", "NESTED.FIRST"],"duplicate")] do
    match machine.toVerilog (flatten := paths) with
    | .error ds =>
      unless ds.any (fun d => d.message.contains reason) do
        throw (IO.userError s!"unexpected diagnostic for {paths}")
    | .ok _ => throw (IO.userError s!"invalid selection accepted {paths}")

/-- Check the actual module interfaces and the number of shared definitions.
Verilator separately checks that both sets of connections execute correctly. -/
def Fixture.checkHierarchy (f : Fixture) (machine : Machine) : IO Unit := do
  if f.inlinePaths.isEmpty then return
  let some full := (machine.toVerilog true true).toOption
    | throw (IO.userError s!"hierarchical export failed for {f.name}")
  let some mixed := (machine.toVerilog (flatten := f.inlinePaths)).toOption
    | throw (IO.userError s!"partial flattening failed for {f.name}")
  let count := fun (s : String) => (s.splitOn "endmodule").length - 1
  let valid ← match f.name with
    | "nested" => do
      checkSelections machine
      pure (count full == 5 && !full.contains " ? " && count mixed == 3 &&
        mixed.contains "stage u (.d(x[0])" && mixed.contains "lane second (" &&
        !mixed.contains " first (" && mixed.contains "always @(posedge x[2])")
    | "register_pair" =>
      pure (count full == 2 && full.contains "capture left_lane (" &&
        full.contains "capture right_lane (" && full.contains "input wire [4:5] payload__data" &&
        full.contains "output wire [7:6] q" && mixed.contains "capture left_lane (" &&
        !mixed.contains "capture right_lane (")
    | "tiles" =>
      pure (count full == 2 && full.contains "tile u__3 (" && full.contains "tile tied (" &&
        !mixed.contains "tile u__3 (" && mixed.contains "and (y[1],")
    | "mapped_bus" =>
      pure (count full == 3 && full.contains "input wire _link0" &&
        full.contains "output wire [1:0] q" && count mixed == 2)
    | "mapped_output" | "mapped_buffer" =>
      pure (count full == 2 && count mixed == 1)
    | "bridge" =>
      pure (count full == 3 && full.contains "output wire _link0" &&
        full.contains "input wire _link0" && count mixed == 2 &&
        !mixed.contains "module producer" && mixed.contains "consumer receive (")
    | _ => pure false
  unless valid do throw (IO.userError s!"wrong hierarchy for {f.name}\n{full}\n{mixed}")

end LeanVHDLTest.Synthesis
