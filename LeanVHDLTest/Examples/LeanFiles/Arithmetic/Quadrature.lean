/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Sampling a rotating complex number

Eight samples per revolution give two sinusoids a quarter period apart.
The testbench rounds both coordinates to integers so Infoview can show
the samples alongside their phase index.
-/

namespace LeanVHDLTest.Examples.Quadrature

/-- Sample the real and imaginary parts every 5 ns, including a full turn. -/
vhdl source where
  library ieee; use ieee.math_real.all; use ieee.math_complex.all;

  entity bench is
  end entity;

  architecture sim of bench is
    signal phase : natural := 0;
    signal in_phase, quadrature : integer := 0;
  begin
    process
      variable point : complex;
    begin
      for k in 0 to 8 loop
        point := polar_to_complex((100.0, get_principal_value(real(k)*math_pi_over_4)));
        phase <= k;
        in_phase <= integer(round(point.re));
        quadrature <= integer(round(point.im));
        wait for 5 ns;
        report integer'image(in_phase) & " " & integer'image(quadrature);
      end loop;
      report "completed";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Quadrature
