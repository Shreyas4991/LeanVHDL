# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: Shreyas Srinivas
# SPDX-License-Identifier: GPL-3.0-only
#
# This file is part of LeanVHDL and is licensed under the GNU General Public
# License v3.0. See LICENSE in the project root for the full license text.

"""These tests compare scalar IEEE 1164 operations in LeanVHDL and GHDL.

The comparison covers every pair of the nine logic values for the tested
binary operators and driver resolution. It also checks negation and resolution
with zero or one driver.

Run after building LeanVHDL.Standard.StdLogic1164. The generated examples
and compiler outputs stay in temporary directories.
"""

import difflib
import pathlib
import shutil
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
if not shutil.which("ghdl"):
    raise SystemExit("GHDL must be installed for this optional differential test.")

LEAN = r'''
import LeanVHDL.Standard.StdLogic1164
open LeanVHDL.ResolvedCore
#eval do
  for a in Logic.all do
    IO.println s!"N {a.toChar} {a.not.toChar}"
    IO.println s!"S {a.toChar} {(Logic.resolve [a]).toChar}"
    for b in Logic.all do
      IO.println s!"P {a.toChar}{b.toChar} {(a.and b).toChar}{(a.or b).toChar}{(a.xor b).toChar}{(Logic.resolve [a,b]).toChar}"
  IO.println s!"E {(Logic.resolve []).toChar}"
'''

source = '''library ieee; use ieee.std_logic_1164.all;
use std.textio.all;
entity scalar_check is end;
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
    write(l, string'("S ")); put(a); write(l, character'(' ')); put(resolved(single)); writeline(output, l);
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
'''
with tempfile.TemporaryDirectory(prefix='circleann-scalar-') as work:
    path=pathlib.Path(work)/'scalar.vhdl';path.write_text(source)
    subprocess.run(['ghdl','-a','--std=08',str(path)],cwd=work,check=True)
    expected=subprocess.check_output(['ghdl','--elab-run','--std=08','scalar_check'],cwd=work,text=True)
    lean_path = pathlib.Path(work) / "Scalar.lean"
    lean_path.write_text(LEAN)
    actual = subprocess.check_output(
        ["lake", "env", "lean", str(lean_path)], cwd=ROOT, text=True
    )
    if actual != expected:
        raise SystemExit("".join(difflib.unified_diff(
            expected.splitlines(keepends=True), actual.splitlines(keepends=True),
            fromfile="GHDL", tofile="Lean"
        )))
    print('GHDL differential scalar checks passed: all 81 input pairs for AND/OR/XOR/resolution; NOT, singleton and empty resolution.')
