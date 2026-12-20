/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only

This file is part of LeanVHDL and is licensed under the GNU General Public
License v3.0. See LICENSE in the project root for the full license text.
-/

import LeanVHDL.VHDLFrontEnd.Elab
import LeanVHDL.ResolvedCore.Basic

/-!
# Shared VHDL examples

The shared fixtures are small VHDL designs embedded in Lean. They illustrate declaration
scopes, a generic record type, a testbench with a suspending procedure and a bank of
generated components with a configuration override.
-/

namespace LeanVHDL.ResolvedCore.Fixtures
open VHDLFrontEnd

vhdl scopeDesign where
package counters is
  function increment(x : integer) return integer;
end package;
package body counters is
  function increment(x : integer) return integer is
  begin
    return x + 1;
  end function;
end package body;

entity counter is
end entity;

architecture sim of counter is
begin
  process
    function reset_value return integer is
    begin
      return 0;
    end function;
  begin
    wait;
  end process;
end architecture;
end vhdl

def scopes : List SourceFile := [{name := "counter.vhd", tree := scopeDesign}]

vhdl typeDesign where
entity frame is
  generic (size : positive := 8);
end entity;

architecture rtl of frame is
  subtype payload is bit_vector(size - 1 downto 0);
  type packet is record
    valid : boolean;
    data : payload;
  end record;
  signal pending : packet;
begin
  process begin wait; end process;
end architecture;
end vhdl

def types : List SourceFile := [{name := "frame.vhd", tree := typeDesign}]

vhdl benchDesign where
entity bench is
end entity;

architecture sim of bench is
  signal trigger : bit := '0';
  procedure toggle(signal line : out bit; value : bit) is
  begin
    line <= transport value after 1 ns;
    wait for 2 ns;
  end procedure;
begin
  process
  begin
    for i in 1 to 3 loop
      toggle(trigger, '1');
      toggle(trigger, '0');
    end loop;
    wait;
  end process;
end architecture;
end vhdl

def bench : List SourceFile := [{name := "bench.vhd", tree := benchDesign}]

vhdl laneDesign where
entity buffer_cell is
  port (d : in bit; q : out bit);
end entity;

architecture direct of buffer_cell is begin q <= d; end;

architecture delayed of buffer_cell is begin q <= d after 3 ns; end;

entity bank is
  generic (n : positive := 3);
  port (x : in bit_vector(1 to n); y : out bit_vector(1 to n));
end;

architecture rtl of bank is
begin
  rows : for i in 1 to n generate
    component buffer_cell is port (d : in bit; q : out bit); end component;
  begin
    u : buffer_cell port map(x(i), y(i));
  end generate;
end;
configuration configured of bank is
  for rtl
    for rows(2)
      for u : buffer_cell
        use entity work.buffer_cell(direct);
      end for;
    end for;
  end for;
end configuration;
end vhdl

def lanes : List SourceFile := [{name := "bank.vhd", tree := laneDesign}]

end LeanVHDL.ResolvedCore.Fixtures
