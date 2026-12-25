# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: LeanVHDL Contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Fingerprint the VHDL sources and dispatch manifests used by the comparison drivers."""

from hashlib import sha256
import platform
import subprocess
from time import monotonic


def fingerprint(root, manifests=False):
    """Hash sorted relative names and content digests independently of checkout location."""
    paths = [p for p in root.rglob("*") if p.suffix.lower() in (".vhd", ".vhdl")]
    if manifests:
        folder = root / "vests/vhdl-93/billowitch"
        paths.append(folder / "compliant/compliant.exp")
        for group in ("analyzer_failure", "simulator_failure"):
            paths.append(folder / "non_compliant" / group / "non_compliant.exp")
    digest = sha256()
    for path in sorted(paths, key=lambda p: p.relative_to(root).as_posix()):
        digest.update(path.relative_to(root).as_posix().encode("utf-8") + b"\0")
        digest.update(sha256(path.read_bytes()).digest())
    return {"files": len(paths), "sha256": digest.hexdigest()}


def verify_inputs(args, expected):
    """Refuse to compare against a silently modified upstream suite."""
    selected = "ghdl" if args.group == "rtl" else args.group
    for group, directory in (("ghdl", args.ghdl_src / "testsuite"), ("ieee", args.ieee_src / "testbench")):
        if selected not in (group, "all", "inputs"):
            continue
        actual = fingerprint(directory.resolve(), group == "ghdl")
        if actual != expected[group]["inputs"]:
            raise ValueError(f"{directory} differs from {expected[group]['revision']}. Observed {actual}")
        print(f"{group} checked {actual['files']} inputs, SHA-256 {actual['sha256']}", flush=True)


class Measurements:
    """Capture commands and elapsed wall time separately from deterministic test outcomes."""

    def __init__(self, root, threads):
        self.root = root
        self.records = []
        self.environment = {
            "system": platform.system(), "machine": platform.machine(), "python": platform.python_version(),
            "lean": subprocess.check_output(["lean", "--version"], text=True, cwd=root).strip(),
            "lean_num_threads": int(threads), "commands": self.records,
        }

    def run(self, name, args):
        """Keep failed runs visible in the local log, even when publication stops."""
        start = monotonic()
        result = subprocess.run(args, cwd=self.root)
        self.records.append({"name": name, "argv": [str(a) for a in args],
                             "exit": result.returncode, "wall_seconds": round(monotonic() - start, 3)})
        result.check_returncode()
