# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: LeanVHDL Contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Render three-way comparisons and isolate differences between GHDL and NVC.

Each tool contributes its own observation. Only reported values and terminal
outcomes participate in comparisons. Diagnostics are supporting evidence.
"""

from collections import defaultdict
from itertools import zip_longest

TOOLS = ("lean", "ghdl", "nvc")
SOURCES = {
    "Declarations": "Differential/Declarations",
    "Behavior": "Differential/Behavior",
    "Language": "Simulation/Language",
    "GenericTypes": "Simulation/GenericTypes",
    "Extrema": "Standard/Extrema",
    "ClockDomains": "Simulation/ClockDomains",
    "SharedMemory": "Simulation/SharedMemory/Bench",
    "Pipeline": "Simulation/Pipeline/Programs",
    "FIFOChain": "Simulation/FIFOChain/Bench",
    "UART": "Simulation/UART/Frames",
    "Synthesis": "CircuitIR/Synthesis",
    "Resolved": "Differential/Resolved",
}


def differs(row, left="ghdl", right="nvc"):
    """Compare two complete observations without depending on the third tool."""
    return any(row[left][key] != row[right][key] for key in ("status", "values"))


def observations(row):
    """Describe each output stream and identify the first divergent stimulus."""
    labels = [row[tool]["status"] for tool in TOOLS]
    if not row["inputs"]:
        return labels, ""
    streams = [row[tool]["values"] for tool in TOOLS]
    labels = [f"{len(values)} samples" if status == "Samples" else status
              for status, values in zip(labels, streams)]
    active = [i for i, tool in enumerate(TOOLS) if row[tool]["status"] == "Samples"]
    differences = []
    for index, values in enumerate(zip_longest(*streams)):
        if len({values[i] for i in active}) > 1:
            differences.append((index, values))
    if not differences:
        return labels, ""
    index, values = differences[0]
    for i in active:
        labels[i] += " · " + (values[i] or "missing")
    stimulus = row["inputs"][index] if index < len(row["inputs"]) else "extra sample"
    count = len(differences)
    units = "position" if count == 1 else "positions"
    return labels, f"{count} differing {units}. First at #{index + 1}, input {stimulus}."


def grouped(rows):
    """Reject duplicate fixtures, invalid streams and incomplete suite inventories."""
    groups = defaultdict(list)
    seen = set()
    for row in rows:
        key = row["suite"], row["test"]
        if key in seen or not all(key):
            raise ValueError(f"Invalid or duplicate three-way fixture {key}")
        seen.add(key)
        for tool in TOOLS:
            result = row[tool]
            if not result["status"] or (result["status"] != "Samples" and result["values"]):
                raise ValueError(f"Inconsistent {tool} observation for {key}")
        if len(row["inputs"]) != len(row["lean"]["values"]):
            raise ValueError(f"Missing native samples for {key}")
        groups[row["suite"]].append(row)
    if set(groups) != set(SOURCES):
        raise ValueError("Incomplete three-way suite inventory")
    return groups


def entry(row, annotations, cell, link=False):
    """Keep the original observations visible beside the reviewed explanations."""
    suite, test = row["suite"], row["test"]
    key = f"{suite}/{test}"
    labels, detail = observations(row)
    notes = [detail, annotations.get("comments", {}).get(key, "")]
    bug = ""
    if differs(row, "lean", "ghdl"):
        bug = annotations["bugs"].get(key, "")
        notes.append(annotations["notes"].get(key, ""))
    if differs(row) or differs(row, "lean", "nvc"):
        notes.append(annotations.get("nvc", {}).get(key, ""))
    title = f"[{suite}]({suite}.md) · " if link else ""
    fields = [*labels, " ".join(filter(None, notes)), bug, row["nvc"]["detail"]]
    return "| " + title + cell(test) + " | " + " | ".join(map(cell, fields)) + " |"


def table(rows, annotations, cell, link=False):
    """Build the same columns for each suite and the cross-simulator report."""
    return ["| Test | LeanVHDL | GHDL | NVC | Notes | GHDL bug | NVC diagnostic |",
            "| --- | --- | --- | --- | --- | --- | --- |",
            *(entry(row, annotations, cell, link) for row in rows), ""]


def summary(rows, diff, shared):
    """Distinguish shared external discrepancies from three different outcomes."""
    ghdl = sum(not differs(r, "lean", "ghdl") for r in diff)
    nvc = sum(not differs(r, "lean", "nvc") for r in diff)
    return [
        f"All three tools agree on {len(rows) - len(diff) - len(shared)} fixtures. "
        f"Of the {len(diff)} external differences, LeanVHDL agrees with GHDL on {ghdl} "
        f"and NVC on {nvc}. All three outcomes differ on {len(diff) - ghdl - nvc}.", "",
        f"On [another {len(shared)} fixtures](Shared.md), GHDL and NVC agree with each other "
        "and differ from LeanVHDL.", "",
    ]


def render(data, annotations, header, titles, cell):
    """Generate an independent index, a differences table and one file per test set."""
    groups = grouped(data["rows"])
    versions = data["compiler"]
    tools = cell(versions["ghdl"].splitlines()[0]) + " · " + cell(versions["nvc"])
    diff = [r for r in data["rows"] if differs(r)]
    shared = [r for r in data["rows"] if not differs(r) and differs(r, "lean", "ghdl")]
    files = {}
    index = [header, "# LeanVHDL, GHDL and NVC", "", tools, "",
             f"GHDL and NVC differ on [**{len(diff)} of {len(data['rows'])} fixtures**](Differences.md). "
             "Each fixture counts once, regardless of the number of input vectors.", "",
             *summary(data["rows"], diff, shared),
             "| Test set | Fixtures | LeanVHDL vs GHDL | LeanVHDL vs NVC | GHDL vs NVC |",
             "| --- | ---: | ---: | ---: | ---: |"]
    for suite, rows in groups.items():
        title = titles.get(suite, suite)
        counts = [sum(differs(r, a, b) for r in rows) for a, b in
                  (("lean", "ghdl"), ("lean", "nvc"), ("ghdl", "nvc"))]
        index.append(f"| [{title}]({suite}.md) | {len(rows)} | " + " | ".join(map(str, counts)) + " |")
        lines = [header, "# " + title, "", tools, "",
                 f"[Test source](../../LeanVHDLTest/{SOURCES[suite]}.lean) · "
                 "[All test sets](README.md) · [GHDL and NVC differences](Differences.md)", ""]
        files[f"NVC/{suite}.md"] = "\n".join(lines + table(rows, annotations, cell))
    index.extend(["", *GUIDE])
    files["NVC/README.md"] = "\n".join(index)
    lines = [header, "# Where GHDL and NVC differ", "", tools, "",
             f"These {len(diff)} fixtures have different outcomes or output streams in GHDL and NVC. "
             "The LeanVHDL column gives a third observation. "
             "See [comparison criteria and reproduction](README.md) and "
             "[VHDL-2008 decisions](../../VHDL2008StandardVsGHDL.md).", ""]
    files["NVC/Differences.md"] = "\n".join(lines + table(diff, annotations, cell, True))
    lines = [header, "# Where GHDL and NVC agree and LeanVHDL differs", "", tools, "",
             "These cases deserve independent review against the language rules. "
             "See [comparison criteria](README.md) and [VHDL-2008 decisions](../../VHDL2008StandardVsGHDL.md).", ""]
    files["NVC/Shared.md"] = "\n".join(lines + table(shared, annotations, cell, True))
    return files


GUIDE = """The last three columns count differences. These are overlapping local tests.
They do not add to the [main regression totals](../Statistics.md).

## What we compare

The [runner](../../LeanVHDLTest/Differential/ThreeWay.lean) uses every fixture in
the listed sets. Declarations and behavior compare analysis decisions. The
[extrema tests](Extrema.md) check predefined minimum and maximum on scalars,
arrays and slices. Language and generic types include invalid designs and valid
controls. The five system sets exercise multiple interacting components.
Successful self-checking simulations must reach the final completion report.

The synthesis and resolved circuit rows compare VHDL simulation on the same
inputs. The [JSON snapshot](../data/nvc.json) preserves every input and output
in order. When streams differ, the tables show the first differing position
across the available streams, numbered from one. A missing sample counts as a
difference. A compiler crash provides no samples.

The comparison uses outcomes and output values. Diagnostic wording, warnings
and elapsed time are excluded. Both external tools can agree on a failure.
Agreement alone cannot settle a [VHDL-2008 rule](../../VHDL2008StandardVsGHDL.md).

## Reproduce

Install GHDL and [NVC](https://www.nickg.me.uk/nvc/) on PATH. From the repository root run

```sh
LEAN_NUM_THREADS=2 python3 tools/test_reports.py nvc --verify
```

Omit `--verify` to refresh the snapshot and tables. Run
`python3 tools/test_reports.py render` to regenerate the tables offline.
The native suite and the GHDL-only commands do not require NVC.
""".split("\n")
