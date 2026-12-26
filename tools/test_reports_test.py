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

    def test_clause_examples(self):
        """Detect a dropped topic or a line link that shifted to another declaration."""
        with TemporaryDirectory() as folder:
            root = Path(folder)
            inventory = root / "VHDL2008Conformance.md"
            examples = root / "RuleCoverage.md"
            inventory.write_text("| 4.9 | Packages | Tested | code |\n| 4.10 | Bodies | Partial | code |")
            (root / "Cases.lean").write_text("private def example := true")
            first = "| 4.9 | Packages | [`Cases.example`](Cases.lean#L1) |"
            last = first.replace("4.9", "4.10")
            examples.write_text(first + "\n" + last)
            reports.check_rule_coverage(root)
            for broken in [first, last + "\n" + first, first + "\n" + last.replace("L1", "L2")]:
                examples.write_text(broken)
                with self.assertRaises(ValueError):
                    reports.check_rule_coverage(root)

    def test_numeric_rejection_retains_both_diagnostics(self):
        """A shared stopping stage can conceal a difference in the reason for rejection."""
        for name in ("ieee", "ieee-bit"):
            _, _, notes, issue = reports.execution_row(
                name, "fixture.vhdl", "length", "analysis", "analysis",
                "no compatible subprogram overload", "prefix of array attribute must be an object name")
            self.assertIn("no compatible overload", notes)
            self.assertIn("invalid prefix", notes)
            self.assertFalse(issue)

    def test_outcome_counts_distinguish_rejection_from_success(self):
        rows = [dict(lean=a, ghdl=b) for a, b in [
            ("analysis", "analysis"), ("witness", "witness"),
            ("analysis-unsupported", "witness"), ("witness", "crash")]]
        self.assertEqual(reports.counts(rows), dict(rows=4, same=2, different=2,
                         unsupported=1, shared_witness=1, ghdl_crash=1))

    def test_language_preview_is_separate_from_published_snapshots(self):
        row = dict(suite="Language", test="nullFormal", lean="Completed", ghdl="Executable abort", notes="")
        snapshot = dict(compiler="GHDL 6", rows=[row])
        annotations = dict(notes={}, bugs={"Language/nullFormal": "Reviewed abort"})
        preview = reports.language_preview(snapshot, annotations)
        self.assertIn("[JSON](language.json)", preview)
        self.assertNotIn("data/local.json", preview)
        self.assertIn("Reviewed abort", preview)
        self.assertIn("Generated executable aborts (1)", preview)
        for rows in ([], [row, row], [dict(row, suite="Other")]):
            with self.assertRaises(ValueError):
                reports.language_preview(dict(snapshot, rows=rows), annotations)

    def test_digest_covers_notes_and_test_names(self):
        row = dict(suite="Native", test="A", lean="Passed", ghdl="", notes="")
        snapshot = {"native": dict(compiler="", rows=[row])}
        start = reports.statistics(snapshot)["native"]
        row["notes"] = "revised"
        revised = reports.statistics(snapshot)["native"]
        self.assertNotEqual(start["sha256"], revised["sha256"])
        self.assertEqual(start["suites"], revised["suites"])

    def test_input_hash_is_portable_and_checks_file_contents(self):
        from audit_inputs import fingerprint
        with TemporaryDirectory() as folder:
            roots = [Path(folder) / name for name in ("left", "right")]
            for root in roots:
                root.mkdir()
                (root / "unit.VHD").write_text("-- one")
            self.assertEqual(fingerprint(roots[0]), fingerprint(roots[1]))
            (roots[1] / "unit.VHD").write_text("-- two")
            self.assertNotEqual(fingerprint(roots[0]), fingerprint(roots[1]))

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
                    "test_fixed": (167, 332), "test_fixed3": (68, 121)}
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

    def test_scheduling_report_distinguishes_activity_from_crashes(self):
        """Keep a simulator assertion failure separate from an internal failure."""
        notes = reports.read(reports.OUT / "annotations.json")
        rows = [dict(suite="Scheduling", test=label, lean="Completed", ghdl=outcome, notes="")
                for label, outcome in [("delayedActivity", "Missing activity"),
                                       ("delayedEmptyValue", "Null access")]]
        data = {"scheduling": dict(compiler="GHDL 6.0.0", rows=rows)}
        output = reports.render(data, notes)
        self.assertIn("GHDL/Scheduling.md", output["README.md"])
        self.assertIn("Missing activity", output["GHDL/Scheduling.md"])
        self.assertIn("delayedEmptyValue", output["GHDL/Crashes.md"])
        self.assertNotIn("delayedActivity", output["GHDL/Crashes.md"])
        rows[0]["test"] = "unreviewed"
        with self.assertRaisesRegex(ValueError, "Missing review"):
            reports.render(data, notes)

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

    def test_vests_language_differences_require_the_reviewed_evidence(self):
        """A new failure on the same input must not inherit a previous verdict."""
        for case, group, lean, ghdl, left, right, issue in [
            ("tc177", "analysis-error", "accepted", "analysis", "",
             "must not be a multi-dimensional array type", "matrix-alias"),
            ("tc489", "compliant", "analysis", "witness",
             "scalar alias bounds or direction differ", "", "scalar-alias-bounds"),
            ("tc2854", "compliant", "input", "witness", "found ':'", "", "colon-based-literal"),
            ("tc2861", "compliant", "input", "witness", "found ':'", "", "colon-based-literal"),
        ]:
            with self.subTest(case=case):
                args = ("vests", case + ".vhd", group, lean, ghdl)
                self.assertEqual(reports.execution_row(*args, left, right)[3], issue)
                self.assertEqual(reports.execution_row(*args, "other", "other")[3], "")

    def test_vests_root_associations_are_an_implementation_choice(self):
        """Root interface policy belongs in Notes and cannot count as a GHDL bug."""
        _, _, note, issue = reports.execution_row(
            "vests", "tc1010.vhd", "compliant", "elaboration", "witness",
            "generic requires an actual or default value", "")
        self.assertIn("ent_a", note)
        self.assertEqual(issue, "")

    def test_vests_crash_requires_internal_diagnostic(self):
        args = ("vests", "tc45.vhd", "compliant", "analysis", "crash", "ambiguous association")
        reason = "analysis eval_scalar_compare: cannot handle IIR_KIND_ARRAY_TYPE_DEFINITION"
        self.assertEqual(reports.execution_row(*args, reason)[3], "array-comparison")
        with self.assertRaisesRegex(ValueError, "Unclassified"):
            reports.execution_row(*args, "type of element is ambiguous")

    def test_file_pairs_cover_the_manifest(self):
        """Every enabled file test has one execution row and readers name a writer."""
        manifest = reports.read(reports.DATA / "vests.json")["rows"]
        files = reports.read(reports.DATA / "vests-files.json")["rows"]
        names = [row["test"].split(" / ") for row in files]
        self.assertCountEqual([name for name, _ in names],
                              [row["test"] for row in manifest if row["suite"] == "file-io"])
        writers = {name for name, role in names if role == "write"}
        readers = [role.removeprefix("read from ") for _, role in names if role != "write"]
        self.assertEqual((len(writers), len(readers)), (93, 89))
        self.assertTrue(set(readers) <= writers)
        self.assertEqual(len(set(readers)), len(readers))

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


class ThreeWayReports(unittest.TestCase):
    """Check that the two external observations are compared independently."""

    @staticmethod
    def sampled(lean, ghdl, nvc):
        """Create a small sampled fixture with a single input bit."""
        row = dict(suite="Resolved", test="pad", inputs=["0", "1"])
        for tool, values in zip(reports.nvc_reports.TOOLS, [lean, ghdl, nvc]):
            row[tool] = dict(status="Samples", values=values, detail="")
        return row

    def test_external_agreement_is_independent_of_lean(self):
        row = self.sampled(["Z", "0"], ["U", "0"], ["U", "0"])
        row["nvc"]["detail"] = "warning"
        self.assertFalse(reports.nvc_reports.differs(row))
        self.assertTrue(reports.nvc_reports.differs(row, "lean", "nvc"))

    def test_equal_counts_can_hide_a_difference(self):
        row = self.sampled(["Z", "0"], ["U", "0"], ["Z", "0"])
        self.assertTrue(reports.nvc_reports.differs(row))
        labels, note = reports.nvc_reports.observations(row)
        self.assertEqual(labels, ["2 samples · Z", "2 samples · U", "2 samples · Z"])
        self.assertIn("#1, input 0", note)

    def test_partial_and_extra_samples(self):
        row = self.sampled(["Z", "0"], ["Z"], ["Z", "0", "1"])
        labels, note = reports.nvc_reports.observations(row)
        self.assertIn("missing", labels[1])
        self.assertIn("2 differing positions", note)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            reports.nvc_reports.grouped([row, row])

    def test_crash_is_distinct_from_rejection(self):
        row = self.sampled([], [], [])
        row["ghdl"]["status"] = "Compiler crash"
        row["nvc"]["status"] = "Rejected"
        self.assertTrue(reports.nvc_reports.differs(row))
        with self.assertRaisesRegex(ValueError, "Missing native samples"):
            reports.nvc_reports.grouped([row])


if __name__ == "__main__":
    unittest.main()
