#!/usr/bin/env python3
# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: Shreyas Srinivas
# SPDX-License-Identifier: GPL-3.0-only
#
# This file is part of LeanVHDL and is licensed under the GNU General Public
# License v3.0. See LICENSE in the project root for the full license text.

"""These tests compare generated Boolean netlists with settled VHDL outputs.

For each design the testbench applies every Boolean input combination and
samples the outputs after a settling interval. The Lean evaluator processes
the same inputs in port order. This checks logic values at the sample points.
Transient behavior and physical timing contracts require separate tests.

Run after `lake build netlist_tests`.
"""

import itertools
import pathlib
import re
import shutil
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
EXE = ROOT / ".lake/build/bin/netlist_tests"

FIXTURES = [
    *[
        (f"output_default_{child}_{parent}",
         f"entity leaf is port(o:out bit:='{child}');end;"
         "architecture rtl of leaf is begin end;"
         "entity t is port(q:out bit);end;"
         f"architecture rtl of t is signal x:bit:='{parent}';begin "
         "u:entity work.leaf port map(o=>x);q<=x;end;",
         [], [("q", "bit")], "digit(q)")
        for child, parent in itertools.product("01", repeat=2)
    ],
    ("individual_output_defaults",
     "entity leaf is port(o:out bit_vector(1 downto 0):=\"10\");end;"
     "architecture rtl of leaf is begin end;"
     "entity t is port(q,r:out bit);end;"
     "architecture rtl of t is signal x:bit:='0';signal y:bit:='1';begin "
     "u:entity work.leaf port map(o(0)=>y,o(1)=>x);q<=x;r<=y;end;",
     [], [("q", "bit"), ("r", "bit")], "digit(q) & digit(r)"),
    ("and_not", "entity t is port(a,b:in bit;q:out bit);end;"
     "architecture rtl of t is signal x:bit;begin x<=a and b;q<=not x;end;",
     [("a", "bit", 1), ("b", "bit", 1)], [("q", "bit")], "digit(q)"),
    ("ieee_operators", "library ieee;use ieee.std_logic_1164.all;"
     "entity t is port(a,b:in std_logic;q:out std_logic);end;"
     "architecture rtl of t is begin q<=not ((a nand b) xor (a xnor (a nor b)));end;",
     [("a", "std_logic", 1), ("b", "std_logic", 1)], [("q", "std_logic")], "digit(q)"),
    ("mux", "entity t is port(a,b:in bit;sel:in boolean;q:out bit);end;"
     "architecture rtl of t is begin process(all) begin "
     "if sel then q<=a;else q<=b;end if;end process;end;",
     [("a", "bit", 1), ("b", "bit", 1), ("sel", "boolean", 1)], [("q", "bit")], "digit(q)"),
    ("named_hierarchy", "entity unusual is port(A:in bit;Q:out bit);end;"
     "architecture impl of unusual is begin Q<=not A;end;"
     "entity t is port(a,b:in bit;q:out bit);end;"
     "architecture rtl of t is signal x:bit;begin "
     "u:entity work.unusual(impl) port map(Q=>x,A=>b);q<=x nand a;end;",
     [("a", "bit", 1), ("b", "bit", 1)], [("q", "bit")], "digit(q)"),
    ("array_positions", "entity t is port(a:in bit_vector(1 downto 0);"
     "q:out bit_vector(1 downto 0));end;"
     "architecture rtl of t is begin q(0)<=not a(1);q(1)<=a(0);end;",
     [("a", "bit_vector(1 downto 0)", 2)], [("q", "bit_vector(1 downto 0)")],
     "digit(q(1)) & digit(q(0))"),
    ("generic_constant", "entity t is generic(N:positive:=3);port(q:out boolean);end;"
     "architecture rtl of t is begin q<=(N=3);end;",
     [], [("q", "boolean")], "digit(q)"),
    ("constant_actual", "entity leaf is port(a:in bit;q:out bit);end;"
     "architecture rtl of leaf is begin q<=a;end;"
     "entity t is port(q:out bit);end;architecture rtl of t is begin "
     "u:entity work.leaf(rtl) port map(a=>'1',q=>q);end;",
     [], [("q", "bit")], "digit(q)"),
    ("transport_annotation", "entity t is port(a:in bit;q:out bit);end;"
     "architecture rtl of t is begin q<=transport not a after 2 ns;end;",
     [("a", "bit", 1)], [("q", "bit")], "digit(q)"),
    ("expression_actual", "entity leaf is port(A:in bit;Q:out bit);end;"
     "architecture rtl of leaf is begin Q<=not A;end;"
     "entity t is port(a,b:in bit;q:out bit);end;architecture rtl of t is begin "
     "u:entity work.leaf(rtl) port map(A=>a and b,Q=>q);end;",
     [("a", "bit", 1), ("b", "bit", 1)], [("q", "bit")], "digit(q)"),
    ("array_constant_actual", "entity leaf is port(A:in bit_vector(1 downto 0);Q:out bit);end;"
     "architecture rtl of leaf is begin Q<=A(1) xor A(0);end;"
     "entity t is port(q:out bit);end;architecture rtl of t is begin "
     'u:entity work.leaf(rtl) port map(A=>"10",Q=>q);end;',
     [], [("q", "bit")], "digit(q)"),
]


def command(args, cwd):
    result = subprocess.run(args, cwd=cwd, text=True, capture_output=True, timeout=60)
    if result.returncode:
        raise RuntimeError(f"{args}:\n{result.stdout}\n{result.stderr}")
    return result.stdout + result.stderr


def check(fixture, directory):
    name, source, inputs, outputs, observation = fixture
    work = directory / name
    work.mkdir()
    design = work / "design.vhdl"
    design.write_text(source)
    width = sum(item[2] for item in inputs)
    cases = ["".join(bits) for bits in itertools.product("01", repeat=width)]
    declarations = "\n".join(f"signal {port}:{kind};" for port, kind, *_ in inputs + outputs)
    ports = ",".join(f"{port}=>{port}" for port, *_ in inputs + outputs)
    statements = []
    for bits in cases:
        offset = 0
        for port, kind, size in inputs:
            value = bits[offset:offset + size]
            offset += size
            if kind == "boolean":
                literal = "true" if value == "1" else "false"
            elif "vector" in kind:
                literal = f'"{value}"'
            else:
                literal = f"'{value}'"
            statements.append(f"{port}<={literal};")
        statements.extend(["wait for 10 ns;", f'report "RESULT:" & {observation};'])
    testbench = f"""library ieee;use ieee.std_logic_1164.all;
entity tb is end;architecture test of tb is
{declarations}
function digit(x:bit) return character is begin
  if x='1' then return '1';else return '0';end if;end;
function digit(x:std_logic) return character is begin
  assert x='0' or x='1' report "non-Boolean output" severity failure;
  if x='1' then return '1';else return '0';end if;end;
function digit(x:boolean) return character is begin
  if x then return '1';else return '0';end if;end;
begin u:entity work.t port map({ports});process begin
{' '.join(statements)} std.env.finish;wait;end process;end;"""
    (work / "tb.vhdl").write_text(testbench)
    command(["ghdl", "-a", "--std=08", "design.vhdl", "tb.vhdl"], work)
    command(["ghdl", "-e", "--std=08", "tb"], work)
    observed = re.findall(r"RESULT:([01]+)", command(
        ["ghdl", "-r", "--std=08", "tb", "--assert-level=error"], work))
    generated = [command([str(EXE), "--eval", "t", bits, str(design)], work).strip() for bits in cases]
    if observed != generated:
        raise AssertionError(f"{name}: GHDL {observed}, generated {generated}")
    return len(cases)


if __name__ == "__main__":
    if not shutil.which("ghdl"):
        raise SystemExit("ghdl is required")
    if not EXE.is_file():
        raise SystemExit("run lake build netlist_tests first")
    with tempfile.TemporaryDirectory(prefix="circleann-netlist-") as directory:
        total = sum(check(fixture, pathlib.Path(directory)) for fixture in FIXTURES)
    print(f"GHDL agreement: {len(FIXTURES)} circuits, {total} Boolean cases; settled logic only.")
