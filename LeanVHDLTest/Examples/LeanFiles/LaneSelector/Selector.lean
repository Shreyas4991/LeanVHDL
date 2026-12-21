/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Selecting a packet from two input lanes

A packet carries a validity bit and a four-bit payload. The selector
forwards both fields together after a one-nanosecond transport delay.
-/

namespace LeanVHDLTest.Examples.LaneSelector

/-- Declare the shared packet types and the combinational selector. -/
vhdl selector where
  package lane_types is
    type packet is record
      valid : bit;
      data : bit_vector(3 downto 0);
    end record;
    type lanes is array (integer range <>) of packet;
  end package;

  use work.lane_types.all;

  entity selector is
    port (inputs : in lanes(0 to 1);
          address : in integer range 0 to 1;
          selected : out packet);
  end entity;

  architecture rtl of selector is
  begin
    selected <= transport inputs(address) after 1 ns;
  end architecture;
end vhdl

end LeanVHDLTest.Examples.LaneSelector
