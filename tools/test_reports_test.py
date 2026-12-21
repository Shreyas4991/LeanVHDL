# Copyright (c) 2026 LeanVHDL Contributors.
# Authors: LeanVHDL Contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Regression checks for the test inventory importer and Markdown renderer."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import test_reports as reports


class TestReports(unittest.TestCase):
    """Check publication boundaries independently of either simulator."""

    def test_missing_ieee_bench(self):
        snapshots = {name: reports.read(reports.DATA / f"{name}.json")
                     for name in ("ieee-syntax", "ieee", "ieee-bit", *reports.WORKERS)}
        reports.check_ieee_coverage(snapshots)
        rows = snapshots["exploratory"]["rows"]
        rows[:] = [row for row in rows if row["test"] != "test_shift"]
        with self.assertRaisesRegex(ValueError, "test_shift"):
            reports.check_ieee_coverage(snapshots)

    def test_literal_table_cells(self):
        value = reports.cell("a|b\n<details>[x](file)  `")
        self.assertNotRegex(value, r"[|\n<\[`]")
        self.assertIn("&#124;", value)
        self.assertIn("&nbsp;", value)

    def test_annotations_only_apply_to_differences(self):
        row = dict(suite="Numeric", test="negativeOrder", lean="1011", ghdl="1011")
        notes = reports.read(reports.OUT / "annotations.json")
        self.assertEqual(reports.explanation(row, notes, True), ("", ""))
        row["ghdl"] = "Compiler crash"
        self.assertIn("range check", reports.explanation(row, notes, True)[1])
        row["test"] = "new fixture"
        with self.assertRaisesRegex(ValueError, "Missing review"):
            reports.explanation(row, notes, True)

    def test_partial_or_failed_inventory(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "ieee.tsv"
            path.write_text(reports.EXECUTION + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Expected 271"):
                reports.inventory("ieee", path, "compiler")
            with path.open("a", encoding="utf-8") as file:
                file.write("test.vhdl\tcase\ttool-error\twitness\texecutable missing\tdone\n")
            with self.assertRaisesRegex(ValueError, "Unexpected tool failure"):
                reports.inventory("ieee", path, "compiler")

    def test_duplicate_rows(self):
        row = dict(suite="Native", test="Simulation.Time", lean="Passed", ghdl="", notes="")
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            reports.render({"native": dict(compiler="", rows=[row, row])}, {})

    def test_unknown_crash_needs_review(self):
        with self.assertRaisesRegex(ValueError, "Unclassified"):
            reports.syntax_row("testsuite/gna/example.vhd", "ok", "crash", "", "unexpected", False)

    def test_diagnostics_do_not_expose_local_paths(self):
        path = "/home/user/testsuite/gna/example.vhd"
        row = reports.syntax_row(path, "reject", "ok", path + ":1:1: bad\x00token", "", False)
        self.assertEqual(row, ("gna", "gna/example.vhd", "LeanVHDL bad token", ""))


if __name__ == "__main__":
    unittest.main()
