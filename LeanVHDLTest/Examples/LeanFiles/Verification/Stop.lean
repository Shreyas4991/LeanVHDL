/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# Returning a status from a nested procedure

The controller waits inside a procedure until the response deadline.
At 3 ns it passes a local status to STD.ENV.STOP. The late response
scheduled for 5 ns never appears, and the caller cannot resume.
-/

namespace LeanVHDLTest.Examples.Verification.Stop

set_option linter.style.emptyLine false in
/-- End the simulation on timeout without terminating the Lean process. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    signal ready : bit;
  begin
    ready <= '1' after 5 ns;

    controller : process
      procedure await_response(code : integer) is
      begin
        wait until ready = '1' for 3 ns;
        if ready = '0' then
          report "Response timed out" severity warning;
          std.env.stop(code);
        end if;
      end procedure;
    begin
      await_response(7);
      report "Response arrived";
      wait;
    end process;
  end architecture;
end vhdl

#trace_vhdl source

end LeanVHDLTest.Examples.Verification.Stop
