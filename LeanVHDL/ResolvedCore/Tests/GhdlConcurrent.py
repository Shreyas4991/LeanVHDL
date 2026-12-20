# Copyright (c) 2026 CircleanN Authors.
# Authors: CircleanN Authors
# SPDX-License-Identifier: GPL-3.0-only
#
# This file is part of LeanVHDL and is licensed under the GNU General Public
# License v3.0. See LICENSE in the project root for the full license text.

"""Concurrent analysis AND elaboration differential checks (GHDL --std=08).

Acceptance is compared after elaboration. Accepted fixtures additionally compare
entity, generate-block, and process cardinalities with GHDL's elaborated tree.
Compiler products and VHDL sources stay in temporary directories. Neither the
reference folder nor a user's GHDL work library is modified.
"""
import argparse
import concurrent.futures
import pathlib
import re
import shutil
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]


def design(declarations="", statements="", ports=""):
    interface = f"port({ports});" if ports else ""
    return f"entity t is {interface} end; architecture a of t is {declarations} begin {statements} end;"


CELL = "entity c is generic(n:positive:=2); port(a:in bit_vector(n-1 downto 0);q:out bit_vector(n-1 downto 0)); end; architecture a of c is begin q<=a; end; "
CASES = [
    ("simple assignment", True, design("", "q <= a after 1 ns;", "a:in bit;q:out bit")),
    ("conditional assignment", True, design("signal a,b,q:bit;", "q <= a when b='1' else b;")),
    ("selected assignment", True, design("signal a,q:bit;", "with a select q <= '1' when '0', '0' when others;")),
    ("explicit process", True, design("signal a,q:bit;", "p:process(all) begin q<=a; end process;")),
    ("postponed process", True, design("signal a,q:bit;", "p:postponed process(a) begin q<=a; end postponed process;")),
    ("postponed assignment", True, design("signal a,q:bit;", "postponed q<=a;")),
    ("postponed assertion", True, design("signal a:bit;", "postponed assert a='0';")),
    ("concurrent procedure", True, design("signal a,q:bit; procedure drive(signal x:out bit; y:bit) is begin x<=y; end;", "drive(q,a);")),
    ("scalar unresolved drivers", False, design("signal q:bit;", "q<='0'; q<='1';")),
    ("resolved drivers", True, "library ieee;use ieee.std_logic_1164.all;" + design("signal q:std_logic;", "q<='0';q<='1';")),
    ("disjoint subelement drivers", True, design("signal q:bit_vector(1 downto 0);", "q(0)<='0';q(1)<='1';")),
    ("overlapping subelement drivers", False, design("signal q:bit_vector(1 downto 0);", "q(0)<='0';q(0)<='1';")),
    ("input cannot be driven", False, design("", "a<='1';", "a:in bit")),
    ("direct entity generics", True, CELL + design("signal a,q:bit_vector(2 downto 0);", "u:entity work.c(a) generic map(n=>3) port map(a,q);")),
    ("default component binding", True, CELL + design("component c is generic(n:positive:=2);port(a:in bit_vector(n-1 downto 0);q:out bit_vector(n-1 downto 0));end component;signal a,q:bit_vector(2 downto 0);", "u:c generic map(3) port map(a,q);")),
    ("named default component ports", True, "entity c is port(a:in bit;q:out bit);end;architecture a of c is begin q<=a;end;" + design("component c is port(q:out bit;a:in bit);end component;signal a,q:bit;", "u:c port map(q,a);")),
    ("entity input constant", True, "entity c is port(a:in bit);end;architecture a of c is begin end;" + design("", "u:entity work.c port map('1');")),
    ("entity input expression", True, "entity c is port(a:in bit);end;architecture a of c is begin end;" + design("signal a,b:bit;", "u:entity work.c port map(a and b);")),
    ("open output", True, "entity c is port(q:out bit);end;architecture a of c is begin q<='1';end;" + design("", "u:entity work.c port map(open);")),
    ("input default open", True, "entity c is port(a:in bit:='1');end;architecture a of c is begin end;" + design("", "u:entity work.c port map(open);")),
    ("required input open", False, "entity c is port(a:in bit);end;architecture a of c is begin end;" + design("", "u:entity work.c port map(open);")),
    ("required generic", False, "entity c is generic(n:positive);end;architecture a of c is begin end;" + design("", "u:entity work.c;")),
    ("width mismatch", False, CELL + design("signal a,q:bit_vector(2 downto 0);", "u:entity work.c generic map(2) port map(a,q);")),
    ("unknown named formal", False, CELL + design("signal a,q:bit_vector(1 downto 0);", "u:entity work.c port map(missing=>a,q=>q);")),
    ("duplicate named formal", False, CELL + design("signal a,q:bit_vector(1 downto 0);", "u:entity work.c port map(a=>a,a=>a,q=>q);")),
    ("positional after named", False, CELL + design("signal a,q:bit_vector(1 downto 0);", "u:entity work.c port map(a=>a,q);")),
    ("opposite directions", True, CELL + design("signal a:bit_vector(0 to 1); signal q:bit_vector(1 downto 0);", "u:entity work.c port map(a,q);")),
    ("individual inputs", True, "entity c is port(p:in bit_vector(1 downto 0));end;architecture a of c is begin end;" + design("signal a,b:bit;", "u:entity work.c port map(p(0)=>a,p(1)=>b);")),
    ("individual unconstrained inputs", True, "entity c is port(p:in bit_vector);end;architecture a of c is begin end;" + design("signal a,b:bit;", "u:entity work.c port map(p(0)=>a,p(1)=>b);")),
    ("individual outputs", True, "entity c is port(p:out bit_vector(1 downto 0));end;architecture a of c is begin p<=\"01\";end;" + design("signal a,b:bit;", "u:entity work.c port map(p(0)=>a,p(1)=>b);")),
    ("individual association hole", False, "entity c is port(p:in bit_vector(1 downto 0):=\"00\");end;architecture a of c is begin end;" + design("signal a:bit;", "u:entity work.c port map(p(0)=>a);")),
    ("individual open", False, "entity c is port(p:out bit_vector(1 downto 0));end;architecture a of c is begin end;" + design("signal a:bit;", "u:entity work.c port map(p(0)=>a,p(1)=>open);")),
    ("individual generic", True, "entity c is generic(p:bit_vector(1 downto 0));end;architecture a of c is begin g:if p(0)='1' generate begin end generate;end;" + design("", "u:entity work.c generic map(p(0)=>'1',p(1)=>'0');")),
    ("descending for generate", True, design("signal a:bit_vector(2 downto 0);", "g:for i in 2 downto 0 generate a(i)<='1';end generate;")),
    ("null for generate", True, design("", "g:for i in 2 to 1 generate begin end generate;")),
    ("enum for generate", True, design("type state is (a,b,c);", "g:for i in state generate begin end generate;")),
    ("if elsif else", True, design("constant n:integer:=2;", "g:if n=1 generate begin elsif n=2 generate begin else generate begin end generate;")),
    ("if inactive", True, design("", "g:if false generate begin end generate;")),
    ("if dynamic rejected", False, design("signal s:boolean;", "g:if s generate begin end generate;")),
    ("case generate", True, design("constant n:integer:=2;", "g:case n generate when 1=> when 2=> when others=> end generate;")),
    ("case overlap", False, design("constant n:integer:=2;", "g:case n generate when 1=> when 1=> when others=> end generate;")),
    ("block", True, design("signal x:bit;", "b:block is signal local_value:bit;begin local_value<=x;end block;")),
    ("block header", True, design("signal x:bit;", "b:block is generic(n:positive:=2);generic map(3);port(a:in bit);port map(x);signal v:bit_vector(n-1 downto 0);begin end block;")),
    ("guarded block", True, "library ieee;use ieee.std_logic_1164.all;" + design("signal e:boolean;", "b:block(e) is signal q:std_logic bus;begin q<=guarded '1';end block;")),
    ("unresolved guarded signal", False, design("signal e:boolean;", "b:block(e) is signal q:bit bus;begin q<=guarded '1';end block;")),
    ("GUARD cannot have a source", False, design("signal e:boolean;", "b:block(e) is begin guard<=true;end block;")),
    ("no enclosing GUARD", False, design("signal q:bit;", "q<=guarded '1';")),
    ("missing architecture", False, "entity c is end;" + design("", "u:entity work.c;")),
    ("default most recent architecture", True, "entity c is end;architecture old of c is begin end;architecture latest of c is begin g:if true generate begin end generate;end;" + design("", "u:entity work.c;")),
    ("procedure driver", True, design("signal q:bit;procedure p(signal x:out bit) is begin x<='1';end;", "p1:process begin p(q);wait;end process;")),
    ("procedure driver conflict", False, design("signal q:bit;procedure p(signal x:out bit) is begin x<='1';end;", "p1:process begin p(q);wait;end process;p2:process begin p(q);wait;end process;")),
]

CONFIG_CELL = "entity c is port(a:in bit;q:out bit);end;architecture first of c is begin q<=a;end;architecture latest of c is begin q<=not a;end;"
CONFIG_ROOT = "entity t is end;architecture a of t is component c is port(a:in bit;q:out bit);end component;signal x,y:bit;"
CASES += [
    ("configuration specification", True, CONFIG_CELL + CONFIG_ROOT + "for all:c use entity work.c(first);begin u:c port map(x,y);end;"),
    ("configuration named instance", True, CONFIG_CELL + CONFIG_ROOT + "for u:c use entity work.c(first);begin u:c port map(x,y);v:c port map(x,open);end;"),
    ("configuration others", True, CONFIG_CELL + CONFIG_ROOT + "for u:c use entity work.c(first);for others:c use entity work.c(latest);begin u:c port map(x,y);v:c port map(x,open);end;"),
    ("configuration open", True, CONFIG_CELL + CONFIG_ROOT + "for all:c use open;begin u:c port map(x,y);end;"),
    ("configuration missing label", False, CONFIG_CELL + CONFIG_ROOT + "for missing:c use entity work.c(first);begin u:c port map(x,y);end;"),
    ("configuration declaration", True, CONFIG_CELL + CONFIG_ROOT + "begin u:c port map(x,y);end;configuration selected of t is for a for u:c use entity work.c(first);end for;end for;end configuration;", "selected"),
    ("configuration instantiation", True, CONFIG_CELL + "configuration selected of c is for first end for;end;" + design("signal x,y:bit;", "u:configuration work.selected port map(x,y);")),
    ("configuration interface maps", True, "entity c is generic(n:positive);port(a:in bit;q:out bit);end;architecture a of c is begin q<=a;end;" + design("component other is generic(m:positive:=2);port(d:in bit;o:out bit);end component;for all:other use entity work.c(a) generic map(n=>m) port map(a=>d,q=>o);signal x,y:bit;", "u:other port map(x,y);")),
]

CASES += [
    ("inertial input name", True, "entity c is port(p:in bit);end;architecture a of c is begin end;" + design("signal x:bit;", "u:entity work.c port map(inertial x);")),
    ("inertial input constant", True, "entity c is port(p:in bit);end;architecture a of c is begin end;" + design("", "u:entity work.c port map(p=>inertial '1');")),
    ("inertial output rejected", False, "entity c is port(p:out bit);end;architecture a of c is begin end;" + design("signal x:bit;", "u:entity work.c port map(inertial x);")),
    ("entity passive process", True, "entity t is port(x:in bit);begin p:process(x) begin assert x='0';end process;end;architecture a of t is begin end;"),
    ("entity active process rejected", False, "entity t is port(x:out bit);begin p:process begin x<='1';wait;end process;end;architecture a of t is begin end;"),
    ("entity active procedure rejected", False, "entity t is port(x:out bit);procedure drive is begin x<='1';end;begin drive;end;architecture a of t is begin end;"),
    ("dynamic record target prefix", True, design("type rec is record f:bit;end record;type vec is array(natural range <>) of rec;signal x:vec(0 to 1);signal i:integer range 0 to 1;", "p:process begin x(i).f<='1';wait;end process;")),
    ("dynamic record prefix conflict", False, design("type rec is record f:bit;end record;type vec is array(natural range <>) of rec;signal x:vec(0 to 1);signal i:integer range 0 to 1;", "p:process begin x(i).f<='1';wait;end process;x(0).f<='0';")),
]

SELECT_CELL = "entity c is end;architecture first of c is begin chosen:if true generate begin end generate;end;architecture latest of c is begin end;"
SELECT_ROOT = "entity t is end;architecture a of t is begin g:for i in 0 to 2 generate component c is end component;begin u:c;end generate;end;"
def configured_block(specification, binding="for all:c use entity work.c(first);end for;"):
    return SELECT_CELL + SELECT_ROOT + f"configuration selected of t is for a for {specification} {binding} end for;end for;end;"
CASES += [
    ("configuration generate index", True, configured_block("g(1)"), "selected"),
    ("configuration generate range", True, configured_block("g(0 to 1)"), "selected"),
    ("configuration all generate iterations", True, configured_block("g"), "selected"),
    ("configuration generate index outside", False, configured_block("g(3)"), "selected"),
    ("configuration empty block index outside", False, configured_block("g(3)", ""), "selected"),
    ("configuration block use clause", True, "package p is component c is end component;end;" + SELECT_CELL + "use work.p.all;entity t is end;architecture a of t is begin u:c;end;configuration selected of t is for a use work.p.all;for all:c use entity work.c(first);end for;end for;end;", "selected"),
    ("nested component configuration", True, SELECT_CELL + "entity d is end;architecture a of d is component c is end component;begin v:c;end;entity t is end;architecture a of t is component d is end component;begin u:d;end;configuration selected of t is for a for u:d use entity work.d(a);for a for v:c use entity work.c(first);end for;end for;end for;end for;end;", "selected"),
    ("configuration if alternative", True, SELECT_CELL + "entity t is end;architecture a of t is begin g:if skipped:false generate begin elsif chosen:true generate component c is end component;begin u:c;else fallback:generate begin end generate;end;configuration selected of t is for a for g(chosen) for all:c use entity work.c(first);end for;end for;end for;end;", "selected"),
    ("configuration case alternative", True, SELECT_CELL + "entity t is end;architecture a of t is begin g:case 1 generate when chosen:1=>component c is end component;begin u:c;when fallback:others=>end generate;end;configuration selected of t is for a for g(chosen) for all:c use entity work.c(first);end for;end for;end for;end;", "selected"),
]

CASES += [
    ("direct entity forward declaration", False, design("", "u:entity work.c;") + "entity c is end;architecture a of c is begin end;"),
    ("direct entity forward architecture", True, "entity c is end;" + design("", "u:entity work.c(a);") + "architecture a of c is begin end;"),
    ("binding specification forward architecture", True, "entity c is end;" + design("component c is end component;for all:c use entity work.c(a);", "u:c;") + "architecture a of c is begin end;"),
    ("default entity declared later", True, design("component c is end component;", "u:c;") + "entity c is end;architecture a of c is begin end;"),
    ("resolved port to unresolved actual", False, "library ieee;use ieee.std_logic_1164.all;entity c is port(q:out std_logic);end;architecture a of c is begin q<='0';q<='1';end;library ieee;use ieee.std_logic_1164.all;" + design("signal q:std_ulogic;", "u:entity work.c port map(q);q<='0';")),
]

CASES += [
    ("unaffected has no driver", True, design("signal q:bit;", "q<=unaffected;q<='1';")),
    ("incremental generic binding", True, "entity c is generic(n:positive:=1);end;architecture a of c is begin g:for i in 1 to n generate begin end generate;end;entity t is end;architecture a of t is component c is generic(n:positive:=2);end component;for all:c use entity work.c(a) generic map(n=>n);begin u:c;end;configuration selected of t is for a for u:c generic map(n=>3);end for;end for;end;", "selected"),
    ("incremental open port binding", True, CONFIG_CELL + CONFIG_ROOT + "for all:c use entity work.c(first) port map(a=>'0',q=>open);begin u:c port map(x,y);end;configuration selected of t is for a for u:c port map(q=>q);end for;end for;end;", "selected"),
    ("incremental nonopen port rejected", False, CONFIG_CELL + CONFIG_ROOT + "for all:c use entity work.c(first) port map(a=>a,q=>q);begin u:c port map(x,y);end;configuration selected of t is for a for u:c port map(q=>q);end for;end for;end;", "selected"),
    ("repeated primary entity aspect without maps", False, CONFIG_CELL + CONFIG_ROOT + "for all:c use entity work.c(first);begin u:c port map(x,y);end;configuration selected of t is for a for u:c use entity work.c(first);end for;end for;end;", "selected"),
]

CASES += [
    ("two resolved ports unresolved actual", False, "library ieee;use ieee.std_logic_1164.all;entity c is port(q:out std_logic);end;architecture a of c is begin q<='0';end;library ieee;use ieee.std_logic_1164.all;" + design("signal q:std_ulogic;", "u:entity work.c port map(q);v:entity work.c port map(q);")),
    ("unresolved port resolved actual", False, "library ieee;use ieee.std_logic_1164.all;entity c is port(q:out std_ulogic);end;architecture a of c is begin q<='0';q<='1';end;library ieee;use ieee.std_logic_1164.all;" + design("signal q:std_logic;", "u:entity work.c port map(q);")),
    ("resolved port combines local drivers", True, "library ieee;use ieee.std_logic_1164.all;entity c is port(q:out std_logic);end;architecture a of c is begin q<='0';q<='1';end;library ieee;use ieee.std_logic_1164.all;" + design("signal q:std_ulogic;", "u:entity work.c port map(q);")),
    ("unguarded guarded target", False, "library ieee;use ieee.std_logic_1164.all;" + design("signal q:std_logic bus;", "q<='1';")),
    ("concurrent null waveform rejected", False, "library ieee;use ieee.std_logic_1164.all;" + design("signal enable:boolean;", "b:block(enable) is signal q:std_logic bus;begin q<=guarded null;end block;")),
]

CASES += [
    ("two undriven output ports", False, "entity c is port(q:out bit);end;architecture a of c is begin end;" + design("signal q:bit;", "u:entity work.c port map(q);v:entity work.c port map(q);")),
    ("two unbound output ports", False, design("component c is port(q:out bit);end component;signal q:bit;", "u:c port map(q);v:c port map(q);")),
]

CASES += [("component visible only in configuration", True,
    "package p is component c is end component;end;" + SELECT_CELL +
    "entity t is end;architecture a of t is begin u:component work.p.c;end;configuration selected of t is for a use work.p.all;for all:c use entity work.c(first);end for;end for;end;", "selected")]

CASES += [
    ("duplicate generate alternative labels", False, design("", "g:if chosen:true generate begin elsif chosen:false generate begin end generate;")),
    ("generate body end label", True, design("", "g:if chosen:true generate begin end chosen;else skipped:generate begin end skipped;end generate g;")),
    ("wrong generate body end label", False, design("", "g:if chosen:true generate begin end wrong;end generate;")),
]

CASES += [
    ("inertial function actual rejected", False, design("function identity(n:integer) return integer is begin return n;end;constant n:integer:=identity(inertial 1);", "")),
    ("inertial generic actual rejected", False, "entity c is generic(n:integer);end;architecture a of c is begin end;" + design("", "u:entity work.c generic map(inertial 1);")),
]


def check_case(n, case, tmp):
    mismatches = []
    spec_only = 0
    label, expected, text, *options = case
    top = options[0] if options else "t"
    work = pathlib.Path(tmp) / str(n)
    work.mkdir()
    source = work / "fixture.vhdl"
    source.write_text(text)
    lean = subprocess.run([str(ROOT / ".lake/build/bin/concurrent_tests"), "--check", top, str(source)], cwd=ROOT, capture_output=True, text=True, timeout=30)
    actual = lean.stdout.splitlines()
    analyzed = subprocess.run(["ghdl", "-a", "--std=08", str(source)], cwd=work, capture_output=True, text=True, timeout=30)
    ghdl = analyzed
    if not analyzed.returncode:
        ghdl = subprocess.run(["ghdl", "--elab-run", "--std=08", top, "--disp-tree=proc", "--stop-time=0ns", "--stop-delta=100"], cwd=work, capture_output=True, text=True, timeout=30)
    accepted = actual[:1] == ["accept"] and lean.returncode == 0
    # GHDL 6.0.0 has no parser support for the 2008 inertial port actual
    # grammar. Only this exact known limitation uses the LRM oracle.
    unsupported = label in {"inertial input name", "inertial input constant"} and "unexpected token 'inertial' in a primary" in ghdl.stderr
    # GHDL currently accepts these invalid block specifications. Keep
    # the mandatory 1076-2008 3.4.2 range check as a named LRM regression.
    range_gap = label in {"configuration generate index outside", "configuration empty block index outside"} and ghdl.returncode == 0
    null_gap = label == "concurrent null waveform rejected" and ghdl.returncode == 0
    llvm_gap = label == "direct entity forward architecture" and "Undefined symbols" in ghdl.stderr and "ARCH__a__DECL_ELAB" in ghdl.stderr
    source_gap = label in {"two undriven output ports", "two unbound output ports"} and ghdl.returncode == 0
    unsupported = unsupported or range_gap or null_gap or llvm_gap or source_gap
    if unsupported:
        spec_only += 1
    if accepted != expected or (not unsupported and (ghdl.returncode == 0) != expected):
        mismatches.append(f"{label}: expected={expected}, Lean={accepted}, GHDL={ghdl.returncode}\nLean: {lean.stderr}\nGHDL: {ghdl.stdout}{ghdl.stderr}")
    elif accepted and not unsupported:
        expected_counts = {
            "entities": ghdl.stdout.count("[entity]"),
            "generates": len(re.findall(r"\[(?:for-generate|if-generate(?: true)?|case-generate(?: true)?)\]", ghdl.stdout)),
            "processes": ghdl.stdout.count("[process]"),
        }
        # GHDL's tree printer emits a placeholder for a null for-generate;
        # IEEE 1076-2008 14.5.3 requires zero elaborated block instances.
        if label == "null for generate":
            expected_counts["generates"] = 0
        # The printer also omits the implicit signal-expression process
        # introduced by 6.5.7.3; the CLI reports visible processes only.
        actual_counts = dict((name, int(value)) for name, value in re.findall(r"(entities|generates|processes)=(\d+)", " ".join(actual)))
        if expected_counts != actual_counts:
            mismatches.append(f"{label}: elaborated tree differs: Lean={actual_counts}, GHDL={expected_counts}\n{ghdl.stdout}")
    return mismatches, spec_only


def main():
    if not shutil.which("ghdl"):
        raise SystemExit("GHDL is required for differential concurrent tests.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--filter", default="")
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not args.skip_build:
        subprocess.run(["lake", "build", "concurrent_tests"], cwd=ROOT, check=True)
    cases = [case for case in CASES if args.filter in case[0]]
    mismatches = []
    spec_only = 0
    with tempfile.TemporaryDirectory(prefix="circleann-concurrent-") as tmp:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures = [pool.submit(check_case, n, case, tmp) for n, case in enumerate(cases)]
            for n, future in enumerate(concurrent.futures.as_completed(futures), 1):
                errors, standard_checks = future.result()
                mismatches.extend(errors)
                spec_only += standard_checks
                if n % 10 == 0 or n == len(cases):
                    print(f"Concurrent fixtures checked: {n}/{len(cases)}", flush=True)
    if mismatches:
        raise SystemExit("\n\n".join(mismatches))
    print(f"Concurrent checks passed: {len(cases)-spec_only} GHDL comparisons, {spec_only} LRM checks for documented GHDL gaps; accepted hierarchy/process cardinalities agree.")


if __name__ == "__main__":
    main()
