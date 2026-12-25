/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDL

/-!
# A transparent D latch

While `enable` is high, `q` follows `d`. The latch closes at 6 ns, so the
change on `d` at 7 ns reaches `q` only when the latch reopens at 9 ns.
-/

namespace LeanVHDLTest.Examples.Latch

/-- Infer a level-sensitive latch from an incomplete conditional assignment. -/
vhdl latch where
  entity d_latch is
    port (enable, d : in bit; q : out bit);
  end entity;

  architecture rtl of d_latch is
  begin
    process(all)
    begin
      if enable = '1' then
        q <= d;
      end if;
    end process;
  end architecture;
end vhdl

#synth_vhdl latch

#netlist_vhdl latch (optimize := true)

/-- Change D with the latch both open and closed. -/
vhdl bench where
  entity bench is
  end entity;

  architecture sim of bench is
    signal enable, d, q : bit;
  begin
    u : entity work.d_latch
      port map (
        enable => enable,
        d      => d,
        q      => q
      );

    enable <= '1' after 2 ns, '0' after 6 ns, '1' after 9 ns;
    d <= '1' after 1 ns, '0' after 3 ns, '1' after 4 ns, '0' after 7 ns;
  end architecture;
end vhdl

#trace_vhdl bench (imports := [latch]) (until := 10 ns)

end LeanVHDLTest.Examples.Latch
