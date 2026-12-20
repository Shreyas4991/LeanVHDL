# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: Shreyas Srinivas
# SPDX-License-Identifier: GPL-3.0-only
#
# This file is part of LeanVHDL and is licensed under the GNU General Public
# License v3.0. See LICENSE in the project root for the full license text.

"""These tests compare how LeanVHDL and GHDL analyze VHDL-2008 process bodies.

Each fixture supplies declarations, statements and an optional sensitivity
list. Both analyzers check the same source against its expected outcome.
The script builds the Lean driver and keeps generated designs in temporary
directories.
"""

import pathlib
import shutil
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
CASES = [
    ("process wait", True, "", "", "wait;"),
    ("sensitive process", True, "(i)", "", "q <= i;"),
    ("wait in sensitive process", False, "(i)", "", "wait;"),
    ("indirect wait", False, "(i)", "procedure pause is begin wait for 1 ns; end;", "pause;"),
    ("procedure wait", True, "", "procedure pause is begin wait for 1 ns; end;", "pause; wait;"),
    ("function wait", False, "", "function f return bit is begin wait; return '1'; end;", "wait;"),
    ("pure capture", False, "", "function f return bit is begin return i; end;", "wait;"),
    ("pure initializer capture", False, "", "function f return bit is variable v : bit := i; begin return v; end;", "wait;"),
    ("constant output formal", False, "", "procedure p(constant x : out integer) is begin null; end;", "wait;"),
    ("impure capture", True, "", "impure function f return bit is begin q <= i; return i; end;", "wait;"),
    ("indirect pure write", False, "", "procedure p is begin q <= '1'; end; function f return bit is begin p; return '1'; end;", "wait;"),
    ("function result mismatch", False, "", "function f return bit is begin return 1; end;", "wait;"),
    ("procedure result", False, "", "procedure p is begin return 1; end;", "wait;"),
    ("return in process", False, "", "", "return;"),
    ("input assignment", False, "", "", "i <= '1'; wait;"),
    ("variable assignment", True, "", "variable x : integer := 0;", "x := x+1; wait;"),
    ("target class mismatch", False, "", "variable x : integer := 0;", "x <= 1; wait;"),
    ("named output actual", True, "", "variable x : integer := 0; procedure p(variable y : inout integer; n : integer := 1) is begin y := y+n; end;", "p(n => 2, y => x); wait;"),
    ("output actual literal", False, "", "procedure p(variable y : out integer) is begin y := 1; end;", "p(1); wait;"),
    ("labelled exit", True, "", "", "outer_loop : for j in 1 to 3 loop loop exit outer_loop; end loop; end loop outer_loop; wait;"),
    ("bad end label", False, "", "", "named_loop : loop null; end loop wrong; wait;"),
    ("exit outside loop", False, "", "", "exit; wait;"),
    ("enumeration loop", True, "", "type phase is (idle,active);", "for p in phase loop null; end loop; wait;"),
    ("range attribute", True, "", "variable v : bit_vector(3 downto 0);", "for j in v'reverse_range loop v(j) := '1'; end loop; wait;"),
    ("case complete", True, "", "variable v : bit;", "case v is when '0' => null; when '1' => null; end case; wait;"),
    ("case overlap", False, "", "variable v : bit;", "case v is when '0' => null; when '0' => null; when others => null; end case; wait;"),
    ("case incomplete", False, "", "variable v : bit;", "case v is when '0' => null; end case; wait;"),
    ("array case complete", True, "", "variable v : bit_vector(1 downto 0);", 'case v is when "00" => null; when "01" => null; when "10" => null; when "11" => null; end case; wait;'),
    ("selected assignment", True, "", "variable v : bit;", "with v select q <= '1' when '0', '0' when others; wait;"),
    ("force/release", True, "", "", "q <= force '1'; q <= release; wait;"),
    ("null transaction", False, "", "", "q <= null; wait;"),
    ("transport waveform", True, "", "", "q <= transport '0' after 1 ns, '1' after 2 ns; wait;"),
    ("assert report", True, "", "", 'assert i = \'1\' report "input" severity warning; report "done" severity note; wait;'),
]


def main():
    if not shutil.which("ghdl"):
        raise SystemExit("GHDL must be installed for this optional differential test.")
    sources = [
        "entity t is port(i : in bit; q : out bit); end; architecture a of t is begin "
        f"process {sensitivity} {declarations} begin {statements} end process; end;"
        for _, _, sensitivity, declarations, statements in CASES
    ]
    subprocess.run(["lake", "build", "behavior_tests"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="circleann-behavior-") as tmp:
        work = pathlib.Path(tmp)
        paths = []
        for n, text in enumerate(sources):
            directory = work / str(n)
            directory.mkdir()
            path = directory / "fixture.vhdl"
            path.write_text(text)
            paths.append(path)
        checked = subprocess.run(
            [str(ROOT / ".lake/build/bin/behavior_tests"), "--check", *map(str, paths)],
            cwd=ROOT, capture_output=True, text=True, check=True,
        )
        actual = checked.stdout.splitlines()
        if len(actual) != len(CASES):
            raise SystemExit(f"Unexpected Lean output: {actual}")
        for n, (case, text, lean_result) in enumerate(zip(CASES, sources, actual)):
            label, expected, _, _, _ = case
            directory = paths[n].parent
            path = paths[n]
            ghdl = subprocess.run(["ghdl", "-a", "--std=08", str(path)], cwd=directory, capture_output=True, text=True)
            if (ghdl.returncode == 0) != expected or (lean_result == "accept") != expected:
                raise SystemExit(f"{label}: expected {expected}, Lean={lean_result}, GHDL={ghdl.returncode}\n{ghdl.stderr}")
    print(f"GHDL differential behavior checks passed: {len(CASES)} accepted/rejected fixtures.")


if __name__ == "__main__":
    main()
