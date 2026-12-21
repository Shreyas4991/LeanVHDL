/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A fixed-point gain stage with two overflow policies

A four-bit signed sample passes through a gain of 1.25. The multiplier
keeps all eight product bits. Two outputs round that product to quarter
steps. One saturates at the positive limit and the other wraps around.
-/

namespace LeanVHDLTest.Examples.FixedGain

/-- Compare saturation, wraparound and ties to even on both sides of zero. -/
vhdl source where
  library ieee; use ieee.fixed_float_types.all; use ieee.fixed_pkg.all;

  entity bench is
  end entity;

  architecture sim of bench is
    subtype sample_t is sfixed(1 downto -2);
    constant gain : sample_t := to_sfixed(1.25, 1, -2);
    signal sample, clipped, wrapped : sample_t;
    signal product : sfixed(3 downto -4);
  begin
    sample <= to_sfixed(1.5, 1, -2),
              to_sfixed(-1.5, 1, -2) after 10 ns,
              to_sfixed(0.5, 1, -2) after 20 ns,
              to_sfixed(-0.5, 1, -2) after 30 ns;

    product <= sample * gain;
    clipped <= resize(product, 1, -2);
    wrapped <= resize(product, 1, -2, fixed_wrap, fixed_round);

    process
    begin
      wait for 5 ns;
      assert to_real(product) = 1.875 severity failure;
      assert to_real(clipped) = 1.75 and to_real(wrapped) = -2.0 severity failure;
      wait for 10 ns;
      assert to_real(clipped) = -2.0 and wrapped = clipped severity failure;
      wait for 10 ns;
      assert to_real(clipped) = 0.5 and wrapped = clipped severity failure;
      wait for 10 ns;
      assert to_real(clipped) = -0.5 and wrapped = clipped severity failure;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.FixedGain
