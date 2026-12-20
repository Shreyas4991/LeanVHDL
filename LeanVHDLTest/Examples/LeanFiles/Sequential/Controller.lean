/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL

/-!
# A request controller with three states

A request starts a transfer on the next rising edge. The controller holds
the busy line until the transfer completes, then acknowledges the request
for one cycle. The process decodes the new state immediately after calling
the transition function. Compare the transitions at 5, 25 and 35 ns.
-/

namespace LeanVHDLTest.Examples.Sequential.Controller

set_option linter.style.emptyLine false in
/-- Exercise an enumerated state variable across repeated waits for clock edges. -/
vhdl source where
  entity bench is
  end entity;

  architecture sim of bench is
    type phase is (idle, working, acknowledge);
    signal clk, request, done, busy, ack : bit;

    function next_phase(current : phase; start, finished : bit) return phase is
    begin
      case current is
        when idle =>
          if start = '1' then return working; end if;
        when working =>
          if finished = '1' then return acknowledge; end if;
        when acknowledge =>
          return idle;
      end case;
      return current;
    end function;
  begin
    clk <= not clk after 5 ns;
    request <= '1' after 2 ns, '0' after 8 ns;
    done <= '1' after 20 ns, '0' after 30 ns;
    process
      variable state : phase := idle;
    begin
      wait until rising_edge(clk);
      state := next_phase(state, request, done);
      busy <= '1' when state = working else '0';
      ack <= '1' when state = acknowledge else '0';
    end process;
  end architecture;
end vhdl

#trace_vhdl source (until := 40 ns)

end LeanVHDLTest.Examples.Sequential.Controller
