# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: Shreyas Srinivas
# SPDX-License-Identifier: GPL-3.0-only
#
# This file is part of LeanVHDL and is licensed under the GNU General Public
# License v3.0. See LICENSE in the project root for the full license text.

"""These tests compare declaration and type analysis in LeanVHDL and GHDL.

Each example places a declaration in a small VHDL-2008 design. The Lean
analyzer and GHDL check the same source against its expected acceptance
or rejection. Run after `lake build`. Compiler outputs stay in temporary
directories.
"""

import json
import pathlib
import shutil
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
CASES = [
    ("real literal", True, "constant x : real := 0.1 + 0.2;"),
    ("integer literal in real context", False, "constant x : real := 1;"),
    ("mixed literal categories", False, "constant x : real := 1.0 + 1;"),
    ("mixed comparison", False, "constant x : boolean := 1 < 2.0;"),
    ("explicit numeric conversion", True, "constant x : real := real(1);"),
    ("real power", True, "constant x : real := 2.0 ** 3;"),
    ("base subtype arithmetic", True, "type small is range 0 to 7; constant x : small := 6 + 6 - 6;"),
    ("constant inferred bounds", True, 'constant x : bit_vector := X"A5";'),
    ("variable needs bounds", False, 'variable x : bit_vector := "10";'),
    ("array length mismatch", False, 'constant x : bit_vector(3 downto 0) := "101";'),
    ("symbolic bounds", True, "type v is array(natural range <>) of bit; variable x : v(n-1 downto 0);"),
    ("nominal enumeration mismatch", False, "type a is (x,y); type b is (x,y); constant c : a := b'(x);"),
    ("access recursion", True, "type node; type link is access node; type node is record tail : link; end record; variable p : link := null;"),
    ("file record element", False, "type f is file of integer; type r is record bad : f; end record;"),
    ("unopened file", True, "type f is file of character; file log : f;"),
    ("descending attribute", True, "subtype backwards is integer range 7 downto 0; constant x : integer := backwards'leftof(3);"),
]


def source(declarations):
    return ("entity t is generic(n : positive := 4); end; architecture a of t is "
            "begin stimulus : process " + declarations + " begin wait; end process; end;")


def main():
    if not shutil.which("ghdl"):
        raise SystemExit("GHDL must be installed for this optional differential test.")
    sources = [source(declarations) for _, _, declarations in CASES]
    program = '''import LeanVHDL.ResolvedCore
import LeanVHDL.VHDLFrontEnd
open LeanVHDL LeanVHDL.ResolvedCore
private def accepted (source : String) : Bool :=
  match VHDLFrontEnd.parse .design source with
  | .error _ => false
  | .ok tree => match Semantic.analyzeFiles [{name := "fixture.vhdl", tree}] with
    | .ok _ => true
    | .error _ => false
'''
    program += "#eval do\n  let cases : List String := [" + ",\n".join(map(json.dumps, sources)) + "]\n"
    program += '  for text in cases do IO.println (if accepted text then "accept" else "reject")\n'
    with tempfile.TemporaryDirectory(prefix="circleann-semantic-") as tmp:
        work = pathlib.Path(tmp)
        lean = work / "Checks.lean"
        lean.write_text(program)
        checked = subprocess.run(["lake", "env", "lean", str(lean)], cwd=ROOT, capture_output=True, text=True)
        if checked.returncode:
            raise SystemExit(checked.stdout + checked.stderr)
        actual = checked.stdout.splitlines()
        if len(actual) != len(CASES):
            raise SystemExit(f"Unexpected Lean output: {actual}")
        for n, ((label, expected, _), text, lean_result) in enumerate(zip(CASES, sources, actual)):
            directory = work / str(n)
            directory.mkdir()
            path = directory / "fixture.vhdl"
            path.write_text(text)
            ghdl = subprocess.run(["ghdl", "-a", "--std=08", str(path)], cwd=directory, capture_output=True, text=True)
            if (ghdl.returncode == 0) != expected or (lean_result == "accept") != expected:
                raise SystemExit(f"{label}: expected {expected}, Lean={lean_result}, GHDL={ghdl.returncode}\n{ghdl.stderr}")
    print(f"GHDL differential semantic checks passed: {len(CASES)} accepted/rejected declaration fixtures.")


if __name__ == "__main__":
    main()
