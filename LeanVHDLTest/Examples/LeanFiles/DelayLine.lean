/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import LeanVHDL.Widgets.Netlist

/-!
# Preserving a delay line during synthesis

The entity directive protects every instance of `delay_line`. The label
directive protects only `u_pair`, leaving `u_plain` available for optimization.
The signal directive keeps an otherwise unobserved probe. Inspect both
exports in Infoview to compare their inverter counts.

This circuit illustrates structural preservation. Actual propagation times
depend on the selected cells, placement and routing.
-/

namespace LeanVHDLTest.Examples.DelayLine

/-- Two cascaded inverters and a buffer, plus two copies of a separate pair. -/
vhdl source where
  library ieee; use ieee.std_logic_1164.all;

  entity delay_line is
    port (d : in std_logic; q : out std_logic);
    attribute dont_touch : string;
    attribute dont_touch of delay_line : entity is "true";
  end entity;

  architecture rtl of delay_line is
    signal tap1, tap2 : std_logic;
  begin
    tap1 <= not d;
    tap2 <= not tap1;
    q <= tap2;
  end architecture;

  library ieee; use ieee.std_logic_1164.all;

  entity pair_stage is
    port (d : in std_logic; q : out std_logic);
  end entity;

  architecture rtl of pair_stage is
  begin
    q <= not (not d);
  end architecture;

  library ieee; use ieee.std_logic_1164.all;

  entity taps is
    port (x : in std_logic_vector(1 downto 0); y : out std_logic_vector(2 downto 0));
  end entity;

  architecture rtl of taps is
    signal probe, unused : std_logic;
    attribute keep : boolean;
    attribute keep of probe : signal is true;
    attribute dont_touch : boolean;
    attribute dont_touch of u_pair : label is true;
  begin
    u_line : entity work.delay_line
      port map (
        d => x(0),
        q => y(0)
      );

    u_pair : entity work.pair_stage
      port map (
        d => x(1),
        q => y(1)
      );

    u_plain : entity work.pair_stage
      port map (
        d => x(1),
        q => y(2)
      );

    probe <= x(0) xor x(1);
    unused <= x(0) or x(1);
  end architecture;
end vhdl

-- Open u_line to inspect the two inverters and buffer. Toggle Original
-- to see the unused OR and the two inversions inside u_plain.
#netlist_vhdl source (top := "taps") (optimize := true)

-- The marked pair keeps both inversions. The plain pair becomes a wire.
#synth_vhdl source (top := "taps") (hierarchical := true) (optimize := true)

-- Protect the entire design without editing each module.
#synth_vhdl source (top := "taps") (hierarchical := true) (optimize := true) (dontTouch := ["*"])

end LeanVHDLTest.Examples.DelayLine
