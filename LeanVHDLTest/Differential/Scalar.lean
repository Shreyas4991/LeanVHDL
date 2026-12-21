/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Ghdl
import LeanVHDL.VHDLFrontEnd.Elab

/-!
# Comparing IEEE 1164 logic tables

The scalar testbench enumerates the nine logic values in VHDL declaration order.
It emits one row per negation and singleton resolution, one row per pair of inputs
and a final row for resolution without drivers. Lean computes the same rows directly.
-/

namespace LeanVHDLTest.Differential.Scalar

open LeanVHDL.ResolvedCore

/-- Print each VHDL result with the input values that produced it. -/
vhdl testbench where
library ieee; use ieee.std_logic_1164.all;
use std.textio.all;

entity scalar_check is
end entity;

architecture test of scalar_check is begin
process
  variable l : line;
  variable pair : std_ulogic_vector(0 to 1);
  variable single : std_ulogic_vector(0 to 0);
  variable empty : std_ulogic_vector(1 to 0);
  procedure put(c : std_ulogic) is begin write(l, std_ulogic'image(c)(2)); end;
begin
  for a in std_ulogic loop
    write(l, string'("N ")); put(a); write(l, character'(' ')); put(not a); writeline(output, l);
    single(0) := a;
    write(l, string'("S ")); put(a); write(l, character'(' '));
    put(resolved(single)); writeline(output, l);
    for b in std_ulogic loop
      pair := (a,b);
      write(l, string'("P ")); put(a); put(b); write(l, character'(' '));
      put(a and b); put(a or b); put(a xor b); put(resolved(pair)); writeline(output, l);
    end loop;
  end loop;
  write(l, string'("E ")); put(resolved(empty)); writeline(output, l);
  wait;
end process;
end;
end vhdl

/-- Evaluate the Lean operators in the same column order as the VHDL testbench. -/
private def rows : Array String := Id.run do
  let mut result := #[]
  for a in Logic.all do
    result := result.push s!"N {a.toChar} {a.not.toChar}"
    result := result.push s!"S {a.toChar} {(Logic.resolve [a]).toChar}"
    for b in Logic.all do
      let ops := String.ofList ([a.and b, a.or b, a.xor b, Logic.resolve [a, b]].map (·.toChar))
      result := result.push s!"P {a.toChar}{b.toChar} {ops}"
  return result.push s!"E {(Logic.resolve []).toChar}"

/-- Require every emitted row and report the inputs for each differing result. -/
def run : IO Unit := withDesign "IEEE 1164" testbench.source fun dir => do
  discard (checkedGhdl dir #["-a", "--std=08", "fixture.vhdl"])
  let out ← checkedGhdl dir #["--elab-run", "--std=08", "scalar_check"]
  let observed := (out.stdout.replace "\r\n" "\n").splitOn "\n"
  unless observed.length == rows.size + 1 && observed.getLast? == some "" do
    throw (IO.userError s!"expected {rows.size} complete rows from GHDL\n{out.stdout}")
  let mut errors := #[]
  for actual in rows, reference in observed do
    if actual != reference then errors := errors.push s!"Lean {actual}, GHDL {reference}"
    let fields := actual.splitOn " "
    Results.record "Scalar" (String.intercalate " " fields.dropLast)
      (fields.getLast?.getD "") ((reference.splitOn " ").getLast?.getD "")
  unless errors.isEmpty do throw (IO.userError (String.intercalate "\n" errors.toList))
  IO.println s!"Scalar: {rows.size} rows passed, including {Logic.all.length ^ 2} input pairs."

end LeanVHDLTest.Differential.Scalar
