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

    def test_completed_ieee_transcripts(self):
        """A blocked or partial bench must not silently replace a matching transcript."""
        rows = reports.read(reports.DATA / "exploratory.json")["rows"]
        by_test = {row["test"]: row for row in rows}
        expected = {"test_shift": (1, 2), "test_breduce_pack": (6, 7),
                    "test_logical": (15, 20), "test_new1164": (10, 11),
                    "test_fixed": (167, 332)}
        for name, (groups, messages) in expected.items():
            with self.subTest(bench=name):
                row = by_test[name]
                self.assertEqual(row["lean"], f"Completed {groups}")
                self.assertEqual(row["ghdl"], row["lean"])
                self.assertEqual(row["notes"], f"All {messages} messages matched.")

    def test_crash_report_uses_current_outcomes(self):
        notes = reports.read(reports.OUT / "annotations.json")
        rows = [dict(suite="Arrays", test="null-concatenation", lean="Completed", ghdl="Compiler crash"),
                dict(suite="Arrays", test="nullMatrices", lean="Equal", ghdl="Unequal"),
                dict(suite="Arrays", test="slow", lean="Completed", ghdl="tool-error")]
        data = {"local": dict(compiler="GHDL 6.0.0", rows=rows)}
        count, text = reports.crash_report(data, notes)
        self.assertEqual(count, 1)
        self.assertIn("trans-chap7.adb:2060", text)
        self.assertNotIn("nullMatrices", text)
        self.assertNotIn("slow", text)
        rows[0]["ghdl"] = "Completed"
        self.assertEqual(reports.crash_report(data, notes)[0], 0)

    def test_guard_executable_failures_are_distinct_from_link_errors(self):
        notes = reports.read(reports.OUT / "annotations.json")
        rows = [dict(suite="Guards", test=label, lean="Rejected", ghdl=outcome)
                for label, outcome in [("guard-late", "Executable abort"),
                                       ("guard-output", "Null access"),
                                       ("guard-null", "Link failure")]]
        count, text = reports.crash_report({"local": dict(compiler="GHDL 6.0.0", rows=rows)}, notes)
        self.assertEqual(count, 2)
        self.assertIn("guard-late", text)
        self.assertIn("guard-output", text)
        self.assertNotIn("guard-null", text)

    def test_vests_crash_requires_internal_diagnostic(self):
        args = ("vests", "tc45.vhd", "compliant", "witness", "crash", "")
        reason = "analysis eval_scalar_compare: cannot handle IIR_KIND_ARRAY_TYPE_DEFINITION"
        self.assertEqual(reports.execution_row(*args, reason)[3], "array-comparison")
        with self.assertRaisesRegex(ValueError, "Unclassified"):
            reports.execution_row(*args, "type of element is ambiguous")

    def test_vests_configuration_probes_are_separate(self):
        manifest = reports.read(reports.DATA / "vests.json")["rows"]
        probes = reports.read(reports.DATA / "vests-config.json")["rows"]
        self.assertEqual(len(manifest), 3096)
        self.assertEqual(len(probes), 10)
        ordinary = {row["test"] for row in manifest if row["suite"] == "compliant"}
        names = {row["test"].split(" / ")[0] for row in probes}
        self.assertEqual(len(names), len(probes))
        self.assertTrue(names <= ordinary)
        for row in probes:
            self.assertEqual(row["suite"], "configurations")
            self.assertRegex(row["test"], r"^tc[0-9]+[.]vhd / [a-z0-9_]+cfg$")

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
